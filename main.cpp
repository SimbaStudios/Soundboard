#include "imgui.h"
#include "backends/imgui_impl_win32.h"
#include "backends/imgui_impl_dx11.h"
#include <d3d11.h>
#include <tchar.h>
#include <array>
#include <string>
#include <algorithm>
#include <filesystem>
#include <vector>
#include <thread>
#include <atomic>
#include <mutex>
#include <Windows.h>
#include <shlobj.h>
#include <mmsystem.h>
#include <string_view>
#include <cstdio>
#include <cctype>
#include <cwctype>
#include <cstdint>
#include <cstring>
#include <commdlg.h>
#include <deque>
#include <condition_variable>
#include <fstream>
#include <functional>
#include <chrono>
#include <cmath>
#include <winhttp.h>
#pragma comment(lib, "winmm.lib")
#pragma comment(lib, "Comdlg32.lib")
#pragma comment(lib, "Shell32.lib")
#pragma comment(lib, "Ole32.lib")
#pragma comment(lib, "Winhttp.lib")

#pragma comment(lib, "d3d11.lib")
#pragma comment(lib, "dxgi.lib")

static ID3D11Device* g_device = nullptr;
static ID3D11DeviceContext* g_context = nullptr;
static IDXGISwapChain* g_swapChain = nullptr;
static ID3D11RenderTargetView* g_mainRTV = nullptr;
static ImGuiStyle g_baseStyle;
static HWND g_mainHwnd = nullptr;
namespace fs = std::filesystem;
struct AudioEntry { fs::path path; std::wstring category; std::string display; };
static std::vector<AudioEntry> g_audioFiles;
static std::vector<std::wstring> g_categories;
static int g_selectedCategory=0;
static fs::path g_appDataRoot,g_soundsRoot,g_dependenciesRoot,g_fontDirectory,g_ffmpegPath,g_ffprobePath,g_ytDlpPath;
static std::atomic<unsigned> g_decodeGeneration{0};
static std::atomic<bool> g_streamEof{false};
static std::atomic<bool> g_streamError{false};
static std::mutex g_pcmMutex;
static std::condition_variable g_pcmSpaceAvailable;
static std::deque<std::vector<char>> g_pcmChunks;
static uint64_t g_pcmBaseChunk=0,g_pcmProducedChunks=0;
static constexpr size_t kPcmQueueLimit=16;
static std::wstring g_playbackState = L"No sound playing - Double-click a sound to play";
static std::thread g_decodeThread;
static std::thread g_audioPumpThread;
static std::atomic<bool> g_audioPumpStop{true};
static std::mutex g_audioRouteMutex;
static std::thread g_dependencyThread,g_urlDownloadThread;
static std::atomic<bool> g_taskActive{false},g_taskFailed{false},g_dependenciesReady{false};
static std::atomic<bool> g_urlDownloadFinished{false},g_urlDownloadSucceeded{false};
static std::atomic<float> g_taskProgress{-1.0f};
static std::mutex g_taskMessageMutex;
static std::wstring g_taskMessage;
static bool g_taskIsDependency=true,g_urlPopupOpen=false;
static bool g_categoryPopupOpen=false;
static std::chrono::steady_clock::time_point g_taskStartedAt{};
static char g_urlInput[2048]{};
static char g_categoryInput[128]{};
static std::atomic<HANDLE> g_decodeProcess{nullptr};
static std::mutex g_decodeProcessMutex;
static fs::path g_currentSource;
struct WaveDevice { UINT id; std::wstring name; std::string label; };
struct WaveBuffer { WAVEHDR header{}; std::vector<char> bytes; bool prepared=false; };
struct WaveRoute { HWAVEOUT handle=nullptr; std::array<WaveBuffer,4> buffers; uint64_t nextChunk=0; UINT resolvedId=0; };
static std::vector<WaveDevice> g_waveDevices;
static WaveRoute g_speakerRoute, g_micRoute;
static int g_micDevice=0;
static bool g_micSharesSpeaker=false;
static bool g_micRouteAvailable=false;
static bool g_audioOpen=false;
static bool g_looping=false;
static std::atomic<unsigned> g_audioLengthMs{0};
static unsigned g_audioPositionMs = 0;
static std::atomic<uint64_t> g_waveDataSize{0};
static uint64_t g_playOffset=0;
static constexpr DWORD kSampleRate=44100,kChannels=2,kBitsPerSample=16,kChunkBytes=32768;
static WAVEFORMATEX g_waveFormat{};
static bool g_wavePaused=false;
static float g_masterVolume=100.0f,g_micVolume=0.0f;
static void StopAudio();
static std::wstring g_configPath,g_savedMicDeviceName;
static HANDLE g_soundWatchHandle=INVALID_HANDLE_VALUE,g_soundWatchStop=nullptr;
static std::thread g_soundWatchThread;
static std::atomic<bool> g_soundRefreshPending{false};
static std::string Utf8(const std::wstring& value) {
    if (value.empty()) return {};
    int n = WideCharToMultiByte(CP_UTF8, 0, value.c_str(), -1, nullptr, 0, nullptr, nullptr);
    std::string out(n, '\0');
    if (n > 1) { WideCharToMultiByte(CP_UTF8, 0, value.c_str(), -1, out.data(), n, nullptr, nullptr); out.pop_back(); }
    return out;
}
static std::wstring FromUtf8(const std::string& value){if(value.empty())return {};int n=MultiByteToWideChar(CP_UTF8,0,value.data(),(int)value.size(),nullptr,0);if(n<=0)return {};std::wstring out((size_t)n,L'\0');MultiByteToWideChar(CP_UTF8,0,value.data(),(int)value.size(),out.data(),n);return out;}
static bool ContainsCaseInsensitiveUtf8(const std::string& text,const std::string& query){
    if(query.empty())return true;const std::wstring wideText=FromUtf8(text),wideQuery=FromUtf8(query);if(wideText.empty()||wideQuery.empty()||wideQuery.size()>wideText.size())return false;
    for(size_t i=0;i+wideQuery.size()<=wideText.size();++i){if(i>0&&wideText[i]>=0xDC00&&wideText[i]<=0xDFFF)continue;if(CompareStringOrdinal(wideText.data()+i,(int)wideQuery.size(),wideQuery.data(),(int)wideQuery.size(),TRUE)==CSTR_EQUAL)return true;}return false;
}
static std::wstring QuoteCommandArg(const std::wstring& value){std::wstring out=L"\"";size_t slashes=0;for(wchar_t c:value){if(c==L'\\'){++slashes;continue;}if(c==L'\"'){out.append(slashes*2+1,L'\\');out.push_back(L'\"');slashes=0;continue;}out.append(slashes,L'\\');slashes=0;out.push_back(c);}out.append(slashes*2,L'\\');out.push_back(L'\"');return out;}
static void SetTaskMessage(const std::wstring& message){std::lock_guard<std::mutex> lock(g_taskMessageMutex);g_taskMessage=message;}
static std::wstring GetTaskMessage(){std::lock_guard<std::mutex> lock(g_taskMessageMutex);return g_taskMessage;}
static std::wstring Lower(std::wstring v);
static bool SplitHttpsUrl(const std::wstring& url,std::wstring& host,std::wstring& path){constexpr wchar_t prefix[]=L"https://";if(url.rfind(prefix,0)!=0)return false;size_t slash=url.find(L'/',std::size(prefix)-1);host=url.substr(std::size(prefix)-1,slash==std::wstring::npos?std::wstring::npos:slash-(std::size(prefix)-1));path=slash==std::wstring::npos?L"/":url.substr(slash);return !host.empty();}
static bool DownloadHttps(const std::wstring& url,const fs::path& destination,const std::function<void(uint64_t,uint64_t)>& progress){
    std::wstring host,path;if(!SplitHttpsUrl(url,host,path))return false;
    HINTERNET session=WinHttpOpen(L"Soundboard/1.0",WINHTTP_ACCESS_TYPE_AUTOMATIC_PROXY,WINHTTP_NO_PROXY_NAME,WINHTTP_NO_PROXY_BYPASS,0);if(!session)return false;
    WinHttpSetTimeouts(session,10000,10000,30000,30000);HINTERNET connection=WinHttpConnect(session,host.c_str(),INTERNET_DEFAULT_HTTPS_PORT,0);if(!connection){WinHttpCloseHandle(session);return false;}
    HINTERNET request=WinHttpOpenRequest(connection,L"GET",path.c_str(),nullptr,WINHTTP_NO_REFERER,WINHTTP_DEFAULT_ACCEPT_TYPES,WINHTTP_FLAG_SECURE);if(!request){WinHttpCloseHandle(connection);WinHttpCloseHandle(session);return false;}
    WinHttpAddRequestHeaders(request,L"User-Agent: SoundboardApp/1.0\r\n",(ULONG)-1L,WINHTTP_ADDREQ_FLAG_ADD|WINHTTP_ADDREQ_FLAG_REPLACE);
    BOOL ok=WinHttpSendRequest(request,WINHTTP_NO_ADDITIONAL_HEADERS,0,WINHTTP_NO_REQUEST_DATA,0,0,0)&&WinHttpReceiveResponse(request,nullptr);DWORD status=0,statusSize=sizeof(status);
    if(ok)ok=WinHttpQueryHeaders(request,WINHTTP_QUERY_STATUS_CODE|WINHTTP_QUERY_FLAG_NUMBER,WINHTTP_HEADER_NAME_BY_INDEX,&status,&statusSize,WINHTTP_NO_HEADER_INDEX)&&status>=200&&status<300;
    DWORD contentLength=0,lengthSize=sizeof(contentLength);if(ok&&!WinHttpQueryHeaders(request,WINHTTP_QUERY_CONTENT_LENGTH|WINHTTP_QUERY_FLAG_NUMBER,WINHTTP_HEADER_NAME_BY_INDEX,&contentLength,&lengthSize,WINHTTP_NO_HEADER_INDEX))contentLength=0;
    std::ofstream output;if(ok){std::error_code ec;fs::create_directories(destination.parent_path(),ec);output.open(destination,std::ios::binary|std::ios::trunc);ok=(bool)output;}
    uint64_t received=0;while(ok){char buffer[65536];DWORD bytes=0;if(!WinHttpReadData(request,buffer,sizeof(buffer),&bytes)){ok=false;break;}if(bytes==0)break;output.write(buffer,bytes);if(!output){ok=false;break;}received+=bytes;if(progress)progress(received,contentLength);}
    if(output.is_open())output.close();if(ok&&contentLength&&received!=contentLength)ok=false;
    WinHttpCloseHandle(request);WinHttpCloseHandle(connection);WinHttpCloseHandle(session);if(!ok){std::error_code ec;fs::remove(destination,ec);}return ok;
}
static std::wstring Lower(std::wstring v) { std::transform(v.begin(), v.end(), v.begin(), towlower); return v; }
static std::string LowerAscii(std::string v) { std::transform(v.begin(),v.end(),v.begin(),[](unsigned char c){return (char)std::tolower(c);}); return v; }
static bool IsSupportedMediaFile(const fs::path& p) {
    // FFmpeg decodes the audio stream from both audio-only files and video containers.
    static const std::vector<std::wstring> exts{
        L".mp3",L".wav",L".wave",L".aac",L".flac",L".ogg",L".oga",L".opus",L".m4a",L".m4b",L".m4p",L".wma",L".aiff",L".aif",L".ape",L".ac3",L".eac3",L".amr",L".au",L".caf",L".dts",L".mka",L".mpc",L".ra",L".tta",L".voc",L".wv",L".mid",L".midi",
        L".mp4",L".m4v",L".mov",L".qt",L".avi",L".mkv",L".webm",L".flv",L".f4v",L".wmv",L".asf",L".mpg",L".mpeg",L".mpe",L".m1v",L".m2v",L".m2ts",L".ts",L".mts",L".m2t",L".vob",L".ogv",L".3gp",L".3g2",L".rm",L".rmvb",L".divx",L".ivf",L".y4m",L".nut",L".mxf",L".wtv",L".dvr-ms",L".amv",L".dat",L".mod",L".tod",L".m2p",L".mpe",L".mpv",L".mpegts",L".mpeg4"
    };
    auto ext=Lower(p.extension().wstring()); return std::find(exts.begin(),exts.end(),ext)!=exts.end();
}
static bool CopyFileIfMissing(const fs::path& source,const fs::path& destination){
    std::error_code ec;if(fs::exists(destination,ec)||source.empty()||!fs::exists(source,ec))return false;
    fs::create_directories(destination.parent_path(),ec);if(ec)return false;ec.clear();fs::copy_file(source,destination,fs::copy_options::none,ec);return !ec;
}
static void SaveConfig();
static bool InitializeAppFolders(const fs::path& executableDirectory){
    PWSTR documents=nullptr;if(FAILED(SHGetKnownFolderPath(FOLDERID_Documents,KF_FLAG_CREATE,nullptr,&documents)))return false;
    g_appDataRoot=fs::path(documents)/L"Soundboard";CoTaskMemFree(documents);
    g_soundsRoot=g_appDataRoot/L"sounds";g_dependenciesRoot=g_appDataRoot/L"dependencies";g_fontDirectory=g_dependenciesRoot/L"fonts";
    std::error_code ec;fs::create_directories(g_soundsRoot,ec);if(ec)return false;fs::create_directories(g_dependenciesRoot,ec);if(ec)return false;
    g_ffmpegPath=g_dependenciesRoot/L"ffmpeg.exe";g_ffprobePath=g_dependenciesRoot/L"ffprobe.exe";g_ytDlpPath=g_dependenciesRoot/L"yt-dlp.exe";

    const fs::path packagedDependencies=executableDirectory/L"dependencies";
    CopyFileIfMissing(packagedDependencies/L"ffmpeg.exe",g_ffmpegPath);
    CopyFileIfMissing(packagedDependencies/L"ffprobe.exe",g_ffprobePath);
    const fs::path packagedFonts=executableDirectory/L"assets"/L"fonts";
    if(fs::exists(packagedFonts,ec))for(const auto& entry:fs::directory_iterator(packagedFonts,ec))if(entry.is_regular_file(ec))CopyFileIfMissing(entry.path(),g_fontDirectory/entry.path().filename());
    fs::create_directories(g_fontDirectory,ec);
    return !ec;
}
static std::string JsonStringField(const std::string& json,const std::string& key){
    const std::string token="\""+key+"\"";size_t pos=json.find(token);if(pos==std::string::npos)return {};pos=json.find(':',pos+token.size());if(pos==std::string::npos)return {};pos=json.find('\"',pos+1);if(pos==std::string::npos)return {};
    std::string value;for(++pos;pos<json.size();++pos){char c=json[pos];if(c=='\"')return value;if(c=='\\'&&pos+1<json.size()){char next=json[++pos];if(next=='/'||next=='\\'||next=='\"')value.push_back(next);else{value.push_back('\\');value.push_back(next);}}else value.push_back(c);}return {};
}
static bool GetLatestYtDlpRelease(std::string& tag){
    const fs::path responsePath=g_dependenciesRoot/L"yt-dlp-release.tmp";const bool downloaded=DownloadHttps(L"https://api.github.com/repos/yt-dlp/yt-dlp/releases/latest",responsePath,{});if(!downloaded)return false;
    std::string json;{std::ifstream input(responsePath,std::ios::binary);json.assign(std::istreambuf_iterator<char>(input),std::istreambuf_iterator<char>());}std::error_code ec;fs::remove(responsePath,ec);tag=JsonStringField(json,"tag_name");return !tag.empty();
}
static bool FileLooksValid(const fs::path& path,uintmax_t minimumBytes=1024*1024){std::error_code ec;return fs::is_regular_file(path,ec)&&fs::file_size(path,ec)>=minimumBytes&&!ec;}
static void SetDownloadProgress(uint64_t received,uint64_t total){g_taskProgress.store(total?(float)((double)received/(double)total):-1.0f);}
static bool RunHiddenProcess(const fs::path& executable,const std::wstring& arguments){
    std::wstring command=QuoteCommandArg(executable.wstring())+L" "+arguments;std::vector<wchar_t> mutableCommand(command.begin(),command.end());mutableCommand.push_back(0);STARTUPINFOW startup{};startup.cb=sizeof(startup);PROCESS_INFORMATION process{};
    if(!CreateProcessW(executable.c_str(),mutableCommand.data(),nullptr,nullptr,FALSE,CREATE_NO_WINDOW,nullptr,nullptr,&startup,&process))return false;
    WaitForSingleObject(process.hProcess,INFINITE);DWORD code=1;GetExitCodeProcess(process.hProcess,&code);CloseHandle(process.hThread);CloseHandle(process.hProcess);return code==0;
}
static bool InstallFfmpegWindowsRelease(){
    const fs::path archive=g_dependenciesRoot/L"ffmpeg-release-essentials.zip";const fs::path extract=g_dependenciesRoot/L"ffmpeg-install-tmp";
    SetTaskMessage(L"Downloading dependencies: FFmpeg Windows release...");g_taskProgress=0.0f;
    if(!DownloadHttps(L"https://www.gyan.dev/ffmpeg/builds/ffmpeg-release-essentials.zip",archive,SetDownloadProgress))return false;
    std::error_code ec;fs::remove_all(extract,ec);ec.clear();fs::create_directories(extract,ec);if(ec)return false;
    wchar_t systemDirectory[MAX_PATH]{};UINT systemLength=GetSystemDirectoryW(systemDirectory,MAX_PATH);if(!systemLength||systemLength>=MAX_PATH)return false;
    const fs::path tar=fs::path(systemDirectory)/L"tar.exe";if(!fs::exists(tar,ec))return false;
    SetTaskMessage(L"Extracting FFmpeg Windows release...");g_taskProgress=-1.0f;
    if(!RunHiddenProcess(tar,L"-xf "+QuoteCommandArg(archive.wstring())+L" -C "+QuoteCommandArg(extract.wstring())))return false;
    fs::path binDirectory;for(fs::recursive_directory_iterator it(extract,fs::directory_options::skip_permission_denied,ec),end;it!=end&&!ec;it.increment(ec))if(it->is_regular_file(ec)&&Lower(it->path().filename().wstring())==L"ffmpeg.exe"){fs::path candidate=it->path().parent_path();if(fs::exists(candidate/L"ffprobe.exe",ec)){binDirectory=candidate;break;}}
    if(binDirectory.empty())return false;
    for(fs::directory_iterator it(binDirectory,ec),end;it!=end&&!ec;it.increment(ec))if(it->is_regular_file(ec)){
        const std::wstring extension=Lower(it->path().extension().wstring()),name=Lower(it->path().filename().wstring());if(name!=L"ffmpeg.exe"&&name!=L"ffprobe.exe"&&extension!=L".dll")continue;
        fs::path staged=g_dependenciesRoot/(it->path().filename().wstring()+L".new");ec.clear();fs::copy_file(it->path(),staged,fs::copy_options::overwrite_existing,ec);if(ec)return false;
        fs::path finalPath=g_dependenciesRoot/it->path().filename();if(!MoveFileExW(staged.c_str(),finalPath.c_str(),MOVEFILE_REPLACE_EXISTING|MOVEFILE_WRITE_THROUGH))return false;
    }
    const bool installed=FileLooksValid(g_ffmpegPath)&&FileLooksValid(g_ffprobePath);ec.clear();fs::remove(archive,ec);ec.clear();fs::remove_all(extract,ec);return installed;
}
static void DependencyWorker(){
    bool warning=false;const bool haveYtDlp=FileLooksValid(g_ytDlpPath);std::string latest;
    SetTaskMessage(L"Checking for yt-dlp updates...");g_taskProgress=-1.0f;
    if(GetLatestYtDlpRelease(latest)){
        std::string current;{std::ifstream versionFile(g_dependenciesRoot/L"yt-dlp.version",std::ios::binary);std::getline(versionFile,current);}
        if(!haveYtDlp||current!=latest){
            SetTaskMessage(L"Downloading dependencies: yt-dlp Windows release...");g_taskProgress=0.0f;const fs::path staged=g_dependenciesRoot/L"yt-dlp.exe.download";
            const std::wstring releaseAsset=L"https://github.com/yt-dlp/yt-dlp/releases/download/"+FromUtf8(latest)+L"/yt-dlp.exe";
            if(DownloadHttps(releaseAsset,staged,SetDownloadProgress)&&FileLooksValid(staged,1024*1024)&&MoveFileExW(staged.c_str(),g_ytDlpPath.c_str(),MOVEFILE_REPLACE_EXISTING|MOVEFILE_WRITE_THROUGH)){
                std::ofstream versionFile(g_dependenciesRoot/L"yt-dlp.version",std::ios::binary|std::ios::trunc);versionFile<<latest;versionFile.close();
            }else{std::error_code ec;fs::remove(staged,ec);warning=true;}
        }
    }else if(!haveYtDlp)warning=true;else warning=true;

    const fs::path ffmpegInstallMarker=g_dependenciesRoot/L"ffmpeg-release-installed.txt";const bool ffmpegWasInstalledBySoundboard=fs::exists(ffmpegInstallMarker);
    if(!ffmpegWasInstalledBySoundboard||!FileLooksValid(g_ffmpegPath)||!FileLooksValid(g_ffprobePath)){
        if(InstallFfmpegWindowsRelease()){std::ofstream marker(ffmpegInstallMarker,std::ios::binary|std::ios::trunc);marker<<"Windows essentials release installed";}
        else warning=true;
    }
    const bool ready=FileLooksValid(g_ytDlpPath)&&FileLooksValid(g_ffmpegPath)&&FileLooksValid(g_ffprobePath);g_dependenciesReady=ready;g_taskProgress=ready?1.0f:-1.0f;
    if(!ready)SetTaskMessage(L"Could not install all dependencies. Check the internet connection and try again.");
    else if(warning)SetTaskMessage(L"Using the installed tools; an update check or update download could not finish.");
    else SetTaskMessage(L"Dependencies are ready.");
    if(ready&&!warning)Sleep(500);g_taskFailed=!ready||warning;g_taskActive=false;
}
static void StartDependencyCheck(){if(g_dependencyThread.joinable())g_dependencyThread.join();g_taskIsDependency=true;g_taskStartedAt=std::chrono::steady_clock::now();g_taskProgress=-1.0f;g_taskFailed=false;g_taskActive=true;SetTaskMessage(L"Checking dependency versions...");g_dependencyThread=std::thread(DependencyWorker);}
static void UpdateYtDlpProgress(const std::string& line){size_t percent=line.find('%');if(percent==std::string::npos)return;size_t begin=percent;while(begin>0&&(std::isdigit((unsigned char)line[begin-1])||line[begin-1]=='.'))--begin;if(begin==percent)return;try{double value=std::stod(line.substr(begin,percent-begin));g_taskProgress=(float)((std::clamp)(value/100.0,0.0,1.0));}catch(...){}}
static void UrlDownloadWorker(std::wstring url,fs::path destination){
    SetTaskMessage(L"Downloading audio with yt-dlp...");g_taskProgress=0.0f;
    const fs::path outputTemplate=destination/L"%(title).160B [%(id)s].%(ext)s";
    std::wstring arguments=L"--no-playlist --no-overwrites --newline --progress --windows-filenames --ffmpeg-location "+QuoteCommandArg(g_dependenciesRoot.wstring())+L" -f bestaudio/best -x --audio-format best -o "+QuoteCommandArg(outputTemplate.wstring())+L" "+QuoteCommandArg(url);
    std::wstring command=QuoteCommandArg(g_ytDlpPath.wstring())+L" "+arguments;std::vector<wchar_t> mutableCommand(command.begin(),command.end());mutableCommand.push_back(0);
    SECURITY_ATTRIBUTES pipeAttributes{sizeof(pipeAttributes),nullptr,TRUE};HANDLE readPipe=nullptr,writePipe=nullptr;HANDLE nul=CreateFileW(L"NUL",GENERIC_READ,FILE_SHARE_READ|FILE_SHARE_WRITE,&pipeAttributes,OPEN_EXISTING,FILE_ATTRIBUTE_NORMAL,nullptr);
    bool success=false;DWORD exitCode=1;
    if(CreatePipe(&readPipe,&writePipe,&pipeAttributes,0)){
        SetHandleInformation(readPipe,HANDLE_FLAG_INHERIT,0);STARTUPINFOW startup{};startup.cb=sizeof(startup);startup.dwFlags=STARTF_USESTDHANDLES;startup.hStdInput=nul;startup.hStdOutput=writePipe;startup.hStdError=writePipe;PROCESS_INFORMATION process{};
        BOOL created=CreateProcessW(g_ytDlpPath.c_str(),mutableCommand.data(),nullptr,nullptr,TRUE,CREATE_NO_WINDOW,nullptr,nullptr,&startup,&process);CloseHandle(writePipe);writePipe=nullptr;if(nul!=INVALID_HANDLE_VALUE){CloseHandle(nul);nul=INVALID_HANDLE_VALUE;}
        if(created){std::string line;char buffer[8192];DWORD bytes=0;while(ReadFile(readPipe,buffer,sizeof(buffer),&bytes,nullptr)&&bytes){for(DWORD i=0;i<bytes;++i){if(buffer[i]=='\r'||buffer[i]=='\n'){if(!line.empty()){UpdateYtDlpProgress(line);line.clear();}}else if((unsigned char)buffer[i]>=0x20||buffer[i]=='\t')line.push_back(buffer[i]);}}if(!line.empty())UpdateYtDlpProgress(line);WaitForSingleObject(process.hProcess,INFINITE);GetExitCodeProcess(process.hProcess,&exitCode);CloseHandle(process.hThread);CloseHandle(process.hProcess);success=exitCode==0;}
        CloseHandle(readPipe);
    }
    if(writePipe)CloseHandle(writePipe);if(nul!=INVALID_HANDLE_VALUE)CloseHandle(nul);
    g_urlDownloadSucceeded=success;g_urlDownloadFinished=true;
    if(success){g_taskProgress=1.0f;SetTaskMessage(L"Audio download complete.");Sleep(600);}else SetTaskMessage(L"The URL could not be downloaded. Check that the source is supported and available.");
    g_taskFailed=!success;g_taskActive=false;
}
static bool StartUrlDownload(const std::wstring& url,const fs::path& destination){
    if(!g_dependenciesReady||g_taskActive)return false;
    const std::wstring lower=Lower(url);if(lower.rfind(L"https://",0)!=0&&lower.rfind(L"http://",0)!=0)return false;
    std::error_code ec;fs::create_directories(destination,ec);if(ec)return false;
    if(g_urlDownloadThread.joinable())g_urlDownloadThread.join();g_taskIsDependency=false;g_taskStartedAt=std::chrono::steady_clock::now();g_taskProgress=0.0f;g_taskFailed=false;g_urlDownloadFinished=false;g_urlDownloadSucceeded=false;g_taskActive=true;SetTaskMessage(L"Preparing audio download...");
    g_urlDownloadThread=std::thread(UrlDownloadWorker,url,destination);return true;
}
static void LoadConfig(){
    if(g_appDataRoot.empty())return;
    g_configPath=(g_appDataRoot/L"config.ini").wstring();
    if(!fs::exists(g_configPath)){
        wchar_t appData[MAX_PATH]{};DWORD n=GetEnvironmentVariableW(L"APPDATA",appData,MAX_PATH);
        if(n&&n<MAX_PATH)CopyFileIfMissing(fs::path(appData)/L"SoundBoard"/L"config.ini",g_configPath);
    }
    g_masterVolume=(float)GetPrivateProfileIntW(L"Audio",L"SpeakerVolume",100,g_configPath.c_str());g_micVolume=(float)GetPrivateProfileIntW(L"Audio",L"MicVolume",0,g_configPath.c_str());
    wchar_t device[512]{};GetPrivateProfileStringW(L"Audio",L"MicDevice",L"",device,(DWORD)std::size(device),g_configPath.c_str());g_savedMicDeviceName=device;
    g_looping=GetPrivateProfileIntW(L"Playback",L"Looping",0,g_configPath.c_str())!=0;
    g_masterVolume=(std::clamp)(g_masterVolume,0.0f,100.0f);g_micVolume=(std::clamp)(g_micVolume,0.0f,100.0f);
    SaveConfig();
}
static void SaveConfig(){
    if(g_configPath.empty())return;wchar_t value[32]{};swprintf_s(value,L"%u",(unsigned)(g_masterVolume+0.5f));WritePrivateProfileStringW(L"Audio",L"SpeakerVolume",value,g_configPath.c_str());
    swprintf_s(value,L"%u",(unsigned)(g_micVolume+0.5f));WritePrivateProfileStringW(L"Audio",L"MicVolume",value,g_configPath.c_str());
    if(g_micDevice>=0&&g_micDevice<(int)g_waveDevices.size())g_savedMicDeviceName=g_waveDevices[g_micDevice].name;
    WritePrivateProfileStringW(L"Audio",L"MicDevice",g_savedMicDeviceName.c_str(),g_configPath.c_str());
    WritePrivateProfileStringW(L"Playback",L"Looping",g_looping?L"1":L"0",g_configPath.c_str());
}
static void RefreshWaveDevices() {
    std::wstring wanted=g_savedMicDeviceName;if(wanted.empty()&&g_micDevice>=0&&g_micDevice<(int)g_waveDevices.size())wanted=g_waveDevices[g_micDevice].name;
    g_waveDevices.clear(); const UINT count=waveOutGetNumDevs();
    for(UINT id=0;id<count;++id){WAVEOUTCAPSW caps{};if(waveOutGetDevCapsW(id,&caps,sizeof(caps))==MMSYSERR_NOERROR){std::wstring name=caps.szPname;g_waveDevices.push_back({id,name,std::to_string(id+1)+": "+Utf8(name)});}}
    g_micDevice=-1;if(!g_waveDevices.empty()){for(int i=0;i<(int)g_waveDevices.size();++i)if(!wanted.empty()&&Lower(g_waveDevices[i].name)==Lower(wanted)){g_micDevice=i;break;}
        if(g_micDevice<0){g_micDevice=0;for(int i=0;i<(int)g_waveDevices.size();++i){auto name=Lower(g_waveDevices[i].name);if(name.find(L"voicemod")!=std::wstring::npos||name.find(L"dummy output")!=std::wstring::npos||name.find(L"cable input")!=std::wstring::npos){g_micDevice=i;break;}}}}
    if(g_micDevice>=0)g_savedMicDeviceName=g_waveDevices[g_micDevice].name;
}
static void CloseRoute(WaveRoute& route) {
    if(!route.handle)return;waveOutReset(route.handle);for(auto& b:route.buffers)if(b.prepared){waveOutUnprepareHeader(route.handle,&b.header,sizeof(WAVEHDR));b.prepared=false;}waveOutClose(route.handle);route.handle=nullptr;
}
static void CloseRoutes(){std::lock_guard<std::mutex> lock(g_audioRouteMutex);CloseRoute(g_speakerRoute);CloseRoute(g_micRoute);g_micSharesSpeaker=false;g_micRouteAvailable=false;g_audioOpen=false;}
static bool QueueWaveBuffer(WaveRoute& route,WaveBuffer& buffer){
    {std::lock_guard<std::mutex> lock(g_pcmMutex);if(route.nextChunk<g_pcmBaseChunk)return false;uint64_t index=route.nextChunk-g_pcmBaseChunk;if(index>=g_pcmChunks.size())return false;buffer.bytes=g_pcmChunks[(size_t)index];}
    const DWORD bytes=(DWORD)buffer.bytes.size();if(!bytes)return false;
    buffer.header={};buffer.header.lpData=buffer.bytes.data();buffer.header.dwBufferLength=bytes;
    if(waveOutPrepareHeader(route.handle,&buffer.header,sizeof(WAVEHDR))!=MMSYSERR_NOERROR)return false;buffer.prepared=true;
    if(waveOutWrite(route.handle,&buffer.header,sizeof(WAVEHDR))!=MMSYSERR_NOERROR){waveOutUnprepareHeader(route.handle,&buffer.header,sizeof(WAVEHDR));buffer.prepared=false;return false;}
    ++route.nextChunk;return true;
}
static bool OpenRoute(WaveRoute& route,UINT deviceId){
    if(waveOutOpen(&route.handle,deviceId,&g_waveFormat,0,0,CALLBACK_NULL)!=MMSYSERR_NOERROR){route.handle=nullptr;return false;}
    waveOutGetID(route.handle,&route.resolvedId);route.nextChunk=0;
    for(auto& b:route.buffers)if(!QueueWaveBuffer(route,b))break;
    return true;
}
static void SetRouteVolume(WaveRoute& route,float percent){std::lock_guard<std::mutex> lock(g_audioRouteMutex);if(route.handle){DWORD v=(DWORD)((std::clamp)(percent,0.0f,100.0f)*655.35f);waveOutSetVolume(route.handle,v|(v<<16));}}
static uint64_t CurrentAudioByte(){std::lock_guard<std::mutex> lock(g_audioRouteMutex);if(!g_audioOpen||!g_speakerRoute.handle)return g_playOffset;MMTIME t{};t.wType=TIME_BYTES;if(waveOutGetPosition(g_speakerRoute.handle,&t,sizeof(t))==MMSYSERR_NOERROR){uint64_t position=g_playOffset+t.u.cb;return g_waveDataSize?(std::min<uint64_t>)(g_waveDataSize,position):position;}return g_playOffset;}
static void PrunePcmChunks(){uint64_t consumed=g_speakerRoute.nextChunk;if(g_micRoute.handle)consumed=(std::min)(consumed,g_micRoute.nextChunk);{std::lock_guard<std::mutex> lock(g_pcmMutex);while(g_pcmBaseChunk<consumed&&!g_pcmChunks.empty()){g_pcmChunks.pop_front();++g_pcmBaseChunk;}}g_pcmSpaceAvailable.notify_one();}
static bool RouteBuffersIdle(const WaveRoute& route){for(const auto& b:route.buffers)if(b.prepared)return false;return true;}
static void PrunePcmChunks();
static void PumpRoute(WaveRoute& route);
static bool StartStreamPlayback(const fs::path& source,uint64_t offsetMs=0){
    std::error_code dependencyError;if(!fs::exists(g_ffmpegPath,dependencyError)){g_playbackState=L"FFmpeg is missing from the Soundboard dependencies folder";return false;}
    const unsigned generation=++g_decodeGeneration;StopAudio();g_currentSource=source;g_waveFormat={};g_waveFormat.wFormatTag=WAVE_FORMAT_PCM;g_waveFormat.nChannels=kChannels;g_waveFormat.nSamplesPerSec=kSampleRate;g_waveFormat.wBitsPerSample=kBitsPerSample;g_waveFormat.nBlockAlign=4;g_waveFormat.nAvgBytesPerSec=kSampleRate*4;
    g_audioLengthMs=0;g_waveDataSize=0;g_playOffset=offsetMs*g_waveFormat.nAvgBytesPerSec/1000;g_audioPositionMs=(unsigned)offsetMs;g_pcmBaseChunk=0;g_pcmProducedChunks=0;{std::lock_guard<std::mutex> lock(g_pcmMutex);g_pcmChunks.clear();}g_streamEof=false;g_streamError=false;
    if(!OpenRoute(g_speakerRoute,WAVE_MAPPER)){g_playbackState=L"Could not open the default speaker output";return false;}
    if(g_micDevice>=0&&g_micDevice<(int)g_waveDevices.size()&&OpenRoute(g_micRoute,g_waveDevices[g_micDevice].id)){g_micRouteAvailable=true;g_micSharesSpeaker=g_micRoute.resolvedId==g_speakerRoute.resolvedId;}
    if(g_micSharesSpeaker){CloseRoute(g_micRoute);g_micRouteAvailable=false;}
    g_audioOpen=true;g_wavePaused=false;SetRouteVolume(g_speakerRoute,g_masterVolume);if(!g_micSharesSpeaker)SetRouteVolume(g_micRoute,g_micVolume);g_playbackState=L"Streaming from disk...";
    g_decodeThread=std::thread([source,generation,offsetMs]{
        auto runCapture=[&](const std::wstring& args,std::string& output)->DWORD{
            SECURITY_ATTRIBUTES sa{sizeof(sa),nullptr,TRUE};HANDLE readPipe=nullptr,writePipe=nullptr;if(!CreatePipe(&readPipe,&writePipe,&sa,0))return 0xffffffff;SetHandleInformation(readPipe,HANDLE_FLAG_INHERIT,0);
            SECURITY_ATTRIBUTES nulSa{sizeof(nulSa),nullptr,TRUE};HANDLE nul=CreateFileW(L"NUL",GENERIC_READ|GENERIC_WRITE,FILE_SHARE_READ|FILE_SHARE_WRITE,&nulSa,OPEN_EXISTING,FILE_ATTRIBUTE_NORMAL,nullptr);
            STARTUPINFOW si{};si.cb=sizeof(si);si.dwFlags=STARTF_USESTDHANDLES;si.hStdInput=nul;si.hStdOutput=writePipe;si.hStdError=nul;PROCESS_INFORMATION pi{};std::vector<wchar_t> cmd(args.begin(),args.end());cmd.push_back(0);
            BOOL created=CreateProcessW(nullptr,cmd.data(),nullptr,nullptr,TRUE,CREATE_NO_WINDOW,nullptr,nullptr,&si,&pi);CloseHandle(writePipe);if(nul!=INVALID_HANDLE_VALUE)CloseHandle(nul);if(!created){CloseHandle(readPipe);return 0xffffffff;}
            char buf[256];DWORD got=0;while(ReadFile(readPipe,buf,sizeof(buf),&got,nullptr)&&got)output.append(buf,got);CloseHandle(readPipe);WaitForSingleObject(pi.hProcess,INFINITE);DWORD code=1;GetExitCodeProcess(pi.hProcess,&code);CloseHandle(pi.hThread);CloseHandle(pi.hProcess);return code;
        };
        std::wstring probe=L"\""+g_ffprobePath.wstring()+L"\" -v error -select_streams a:0 -show_entries format=duration -of default=noprint_wrappers=1:nokey=1 \""+source.wstring()+L"\"";std::string durationText;runCapture(probe,durationText);
        try{double seconds=std::stod(durationText);g_audioLengthMs=(unsigned)(seconds*1000.0);g_waveDataSize=(uint64_t)(seconds*g_waveFormat.nAvgBytesPerSec);}catch(...){g_audioLengthMs=0;g_waveDataSize=0;}
        std::wstring seconds=std::to_wstring(offsetMs/1000.0);std::wstring args=L"\""+g_ffmpegPath.wstring()+L"\" -nostdin -v error -ss "+seconds+L" -i \""+source.wstring()+L"\" -map 0:a:0 -vn -sn -dn -ac 2 -ar 44100 -c:a pcm_s16le -f s16le pipe:1";
        SECURITY_ATTRIBUTES sa{sizeof(sa),nullptr,TRUE};HANDLE readPipe=nullptr,writePipe=nullptr;if(!CreatePipe(&readPipe,&writePipe,&sa,0)){g_streamError=true;g_streamEof=true;return;}SetHandleInformation(readPipe,HANDLE_FLAG_INHERIT,0);
        SECURITY_ATTRIBUTES nulSa{sizeof(nulSa),nullptr,TRUE};HANDLE nul=CreateFileW(L"NUL",GENERIC_READ|GENERIC_WRITE,FILE_SHARE_READ|FILE_SHARE_WRITE,&nulSa,OPEN_EXISTING,FILE_ATTRIBUTE_NORMAL,nullptr);STARTUPINFOW si{};si.cb=sizeof(si);si.dwFlags=STARTF_USESTDHANDLES;si.hStdInput=nul;si.hStdOutput=writePipe;si.hStdError=nul;PROCESS_INFORMATION pi{};std::vector<wchar_t> cmd(args.begin(),args.end());cmd.push_back(0);
        BOOL created=CreateProcessW(nullptr,cmd.data(),nullptr,nullptr,TRUE,CREATE_NO_WINDOW,nullptr,nullptr,&si,&pi);CloseHandle(writePipe);if(nul!=INVALID_HANDLE_VALUE)CloseHandle(nul);if(!created){CloseHandle(readPipe);g_streamError=true;g_streamEof=true;return;}
        {std::lock_guard<std::mutex> lock(g_decodeProcessMutex);if(generation==g_decodeGeneration.load())g_decodeProcess=pi.hProcess;else TerminateProcess(pi.hProcess,1);}
        bool eof=false;while(!eof&&generation==g_decodeGeneration.load()){
            {std::unique_lock<std::mutex> lock(g_pcmMutex);g_pcmSpaceAvailable.wait(lock,[&]{return g_pcmChunks.size()<kPcmQueueLimit||generation!=g_decodeGeneration.load();});if(generation!=g_decodeGeneration.load())break;}
            std::vector<char> chunk(kChunkBytes);DWORD total=0;while(total<kChunkBytes){DWORD got=0;if(!ReadFile(readPipe,chunk.data()+total,kChunkBytes-total,&got,nullptr)||got==0){eof=true;break;}total+=got;}
            total-=total%(DWORD)g_waveFormat.nBlockAlign;if(total){chunk.resize(total);{std::lock_guard<std::mutex> lock(g_pcmMutex);g_pcmChunks.push_back(std::move(chunk));++g_pcmProducedChunks;} }
        }
        CloseHandle(readPipe);if(generation!=g_decodeGeneration.load())TerminateProcess(pi.hProcess,1);WaitForSingleObject(pi.hProcess,INFINITE);DWORD code=1;GetExitCodeProcess(pi.hProcess,&code);{std::lock_guard<std::mutex> lock(g_decodeProcessMutex);if(g_decodeProcess.load()==pi.hProcess)g_decodeProcess=nullptr;}CloseHandle(pi.hThread);CloseHandle(pi.hProcess);
        if(code!=0&&generation==g_decodeGeneration.load())g_streamError=true;g_streamEof=true;
    });
    g_audioPumpStop=false;
    g_audioPumpThread=std::thread([]{while(!g_audioPumpStop.load()){ {std::lock_guard<std::mutex> lock(g_audioRouteMutex);if(g_audioOpen){PumpRoute(g_speakerRoute);PumpRoute(g_micRoute);PrunePcmChunks();}}Sleep(5);}});
    return true;
}
static void PumpRoute(WaveRoute& route){if(!route.handle)return;for(auto& b:route.buffers){if(b.prepared&&(b.header.dwFlags&WHDR_DONE)){waveOutUnprepareHeader(route.handle,&b.header,sizeof(WAVEHDR));b.prepared=false;}if(!b.prepared)QueueWaveBuffer(route,b);}}
static void ScanSounds() {
    std::wstring previousCategory;if(g_selectedCategory>=0&&g_selectedCategory<(int)g_categories.size())previousCategory=g_categories[g_selectedCategory];
    g_audioFiles.clear(); g_categories.clear(); g_categories.emplace_back(L"All");
    std::error_code ec; fs::path root=g_soundsRoot;
    if (!fs::exists(root, ec)) { g_playbackState=L"Sounds folder not found"; return; }
    for (fs::directory_iterator it(root,ec),end; it!=end && !ec; it.increment(ec)) if (it->is_directory(ec)) g_categories.push_back(it->path().filename().wstring());
    std::sort(g_categories.begin()+1,g_categories.end(),[](auto&a,auto&b){return Lower(a)<Lower(b);});
    for (fs::recursive_directory_iterator it(root,fs::directory_options::skip_permission_denied,ec),end;it!=end && !ec;it.increment(ec)) {
        if (!it->is_regular_file(ec) || !IsSupportedMediaFile(it->path())) continue;
        auto rel=it->path().parent_path().lexically_relative(root); std::wstring cat=(rel.empty()||rel==L".")?L"Uncategorized":rel.wstring();
        if (std::find(g_categories.begin(),g_categories.end(),cat)==g_categories.end()) g_categories.push_back(cat);
        g_audioFiles.push_back({it->path(),cat,Utf8(it->path().filename().wstring())});
    }
    std::sort(g_audioFiles.begin(),g_audioFiles.end(),[](const auto&a,const auto&b){return LowerAscii(a.display)<LowerAscii(b.display);});
    std::sort(g_categories.begin()+1,g_categories.end(),[](const auto&a,const auto&b){return Lower(a)<Lower(b);});
    g_selectedCategory=0;if(!previousCategory.empty()){auto it=std::find(g_categories.begin(),g_categories.end(),previousCategory);if(it!=g_categories.end())g_selectedCategory=(int)(it-g_categories.begin());}
    if (g_audioFiles.empty()) g_playbackState=L"No supported audio files found";
}
static bool CreateCategory(const std::wstring& name) {
    if(name.empty()||name==L"."||name==L".."||name.back()==L'.'||name.back()==L' '||Lower(name)==L"all"||Lower(name)==L"uncategorized"){
        g_playbackState=L"Enter a valid category name";return false;
    }
    if(name.find_first_of(L"\\/:*?\"<>|")!=std::wstring::npos||std::any_of(name.begin(),name.end(),[](wchar_t c){return c<32;})){
        g_playbackState=L"Category names cannot contain \\ / : * ? \" < > |";return false;
    }
    std::wstring device=Lower(fs::path(name).stem().wstring());
    if(device==L"con"||device==L"prn"||device==L"aux"||device==L"nul"||
       (device.size()==4&&(device.substr(0,3)==L"com"||device.substr(0,3)==L"lpt")&&device[3]>=L'1'&&device[3]<=L'9')){
        g_playbackState=L"That name is reserved by Windows";return false;
    }
    std::error_code ec;fs::path path=g_soundsRoot/name;
    if(fs::exists(path,ec)){g_playbackState=L"A category with that name already exists";return false;}
    ec.clear();if(!fs::create_directory(path,ec)||ec){g_playbackState=L"Could not create the category folder";return false;}
    ScanSounds();g_soundRefreshPending=false;
    auto it=std::find(g_categories.begin(),g_categories.end(),name);if(it!=g_categories.end())g_selectedCategory=(int)(it-g_categories.begin());
    g_playbackState=L"Created category: "+name;return true;
}
static void StartSoundFolderWatcher(){
    g_soundWatchHandle=FindFirstChangeNotificationW(g_soundsRoot.c_str(),TRUE,FILE_NOTIFY_CHANGE_FILE_NAME|FILE_NOTIFY_CHANGE_DIR_NAME|FILE_NOTIFY_CHANGE_LAST_WRITE|FILE_NOTIFY_CHANGE_SIZE);
    if(g_soundWatchHandle==INVALID_HANDLE_VALUE)return;g_soundWatchStop=CreateEventW(nullptr,TRUE,FALSE,nullptr);if(!g_soundWatchStop){FindCloseChangeNotification(g_soundWatchHandle);g_soundWatchHandle=INVALID_HANDLE_VALUE;return;}
    g_soundWatchThread=std::thread([]{HANDLE events[]={g_soundWatchStop,g_soundWatchHandle};for(;;){DWORD result=WaitForMultipleObjects(2,events,FALSE,INFINITE);if(result==WAIT_OBJECT_0)break;if(result!=WAIT_OBJECT_0+1)break;g_soundRefreshPending=true;if(!FindNextChangeNotification(g_soundWatchHandle))break;}});
}
static void StopSoundFolderWatcher(){if(g_soundWatchStop)SetEvent(g_soundWatchStop);if(g_soundWatchThread.joinable())g_soundWatchThread.join();if(g_soundWatchHandle!=INVALID_HANDLE_VALUE){FindCloseChangeNotification(g_soundWatchHandle);g_soundWatchHandle=INVALID_HANDLE_VALUE;}if(g_soundWatchStop){CloseHandle(g_soundWatchStop);g_soundWatchStop=nullptr;}}
static void ImportAudioFiles(){
    wchar_t selectedFiles[32768]{};OPENFILENAMEW dialog{};dialog.lStructSize=sizeof(dialog);dialog.hwndOwner=g_mainHwnd;dialog.lpstrFilter=L"Audio and video media\0*.mp3;*.wav;*.wave;*.aac;*.flac;*.ogg;*.oga;*.opus;*.m4a;*.m4b;*.wma;*.aiff;*.ape;*.ac3;*.amr;*.caf;*.mp4;*.m4v;*.mov;*.avi;*.mkv;*.webm;*.flv;*.wmv;*.mpg;*.mpeg;*.m2ts;*.ts;*.mts;*.vob;*.ogv;*.3gp;*.3g2;*.rm;*.rmvb;*.mxf;*.wtv;*.dvr-ms\0All files\0*.*\0\0";dialog.lpstrFile=selectedFiles;dialog.nMaxFile=(DWORD)std::size(selectedFiles);dialog.lpstrTitle=L"Import audio or video into the selected category";dialog.Flags=OFN_EXPLORER|OFN_ALLOWMULTISELECT|OFN_FILEMUSTEXIST|OFN_PATHMUSTEXIST|OFN_HIDEREADONLY|OFN_NOCHANGEDIR;
    if(!GetOpenFileNameW(&dialog))return;
    std::vector<fs::path> sources;std::wstring first=selectedFiles;wchar_t* item=selectedFiles+first.size()+1;
    if(!*item)sources.emplace_back(first);else{fs::path directory(first);while(*item){sources.push_back(directory/item);item+=wcslen(item)+1;}}
    fs::path destination=g_soundsRoot;if(g_selectedCategory>0&&g_categories[g_selectedCategory]!=L"Uncategorized")destination/=g_categories[g_selectedCategory];
    std::error_code ec;fs::create_directories(destination,ec);if(ec){g_playbackState=L"Could not create the selected category folder";return;}
    unsigned imported=0,skipped=0;for(const auto& source:sources){if(!IsSupportedMediaFile(source)){++skipped;continue;}fs::path target=destination/source.filename();
        ec.clear();if(fs::exists(target,ec)){unsigned suffix=2;do{target=destination/(source.stem().wstring()+L" ("+std::to_wstring(suffix++)+L")"+source.extension().wstring());ec.clear();}while(fs::exists(target,ec));}
        ec.clear();if(fs::copy_file(source,target,fs::copy_options::none,ec))++imported;else ++skipped;
    }
    ScanSounds();g_soundRefreshPending=false;g_playbackState=L"Imported "+std::to_wstring(imported)+L" audio file(s)"+(skipped?L"; skipped "+std::to_wstring(skipped):L"");
}
static void StopAudio() {
    g_audioPumpStop=true;if(g_audioPumpThread.joinable()&&g_audioPumpThread.get_id()!=std::this_thread::get_id())g_audioPumpThread.join();
    g_streamEof=true;g_pcmSpaceAvailable.notify_all();HANDLE duplicate=nullptr; {std::lock_guard<std::mutex> lock(g_decodeProcessMutex);HANDLE decoding=g_decodeProcess.load();if(decoding&&DuplicateHandle(GetCurrentProcess(),decoding,GetCurrentProcess(),&duplicate,0,FALSE,DUPLICATE_SAME_ACCESS))TerminateProcess(duplicate,1);} if(duplicate)CloseHandle(duplicate);
    if(g_decodeThread.joinable()&&g_decodeThread.get_id()!=std::this_thread::get_id())g_decodeThread.join();CloseRoutes();
    {std::lock_guard<std::mutex> lock(g_pcmMutex);g_pcmChunks.clear();g_pcmBaseChunk=0;g_pcmProducedChunks=0;}
}
static void StartDecode(const fs::path& source,uint64_t seekMs=0) { if(!StartStreamPlayback(source,seekMs))return; }
static void UpdateAudio() {
    if(g_audioOpen&&!g_wavePaused){uint64_t byte=CurrentAudioByte();g_audioPositionMs=(unsigned)(byte*1000/g_waveFormat.nAvgBytesPerSec);unsigned length=g_audioLengthMs.load();if(length>0)g_audioPositionMs=(std::min)(g_audioPositionMs,length);
        uint64_t produced=0;{std::lock_guard<std::mutex> lock(g_pcmMutex);produced=g_pcmProducedChunks;}if(produced>0&&g_playbackState==L"Streaming from disk...")g_playbackState=g_micSharesSpeaker?L"Playing - select a separate virtual mic output for Mic volume":g_micRouteAvailable?L"Playing":L"Playing - mic output unavailable";
        bool speakerDone=false,micDone=false;{std::lock_guard<std::mutex> lock(g_audioRouteMutex);speakerDone=g_speakerRoute.nextChunk>=produced&&RouteBuffersIdle(g_speakerRoute);micDone=!g_micRoute.handle||(g_micRoute.nextChunk>=produced&&RouteBuffersIdle(g_micRoute));}
        if(g_streamEof&&speakerDone&&micDone){const bool failed=g_streamError.load();StopAudio();if(g_looping&&!failed&&produced>0)StartDecode(g_currentSource);else g_playbackState=failed?L"FFmpeg could not play this media file":L"Finished";}}
}
static UINT GetWindowDpi(HWND hwnd) {
    using GetDpiForWindowFn = UINT(WINAPI*)(HWND);
    static auto getDpiForWindow = reinterpret_cast<GetDpiForWindowFn>(GetProcAddress(GetModuleHandleW(L"user32.dll"), "GetDpiForWindow"));
    return getDpiForWindow ? getDpiForWindow(hwnd) : 96;
}
extern IMGUI_IMPL_API LRESULT ImGui_ImplWin32_WndProcHandler(HWND, UINT, WPARAM, LPARAM);

static void CreateRenderTarget() {
    ID3D11Texture2D* backBuffer = nullptr;
    g_swapChain->GetBuffer(0, IID_PPV_ARGS(&backBuffer));
    g_device->CreateRenderTargetView(backBuffer, nullptr, &g_mainRTV);
    backBuffer->Release();
}
static void CleanupRenderTarget() { if (g_mainRTV) { g_mainRTV->Release(); g_mainRTV = nullptr; } }
static bool CreateDeviceD3D(HWND hwnd) {
    DXGI_SWAP_CHAIN_DESC sd{}; sd.BufferCount = 2; sd.BufferDesc.Format = DXGI_FORMAT_R8G8B8A8_UNORM;
    sd.BufferDesc.RefreshRate.Numerator = 60; sd.BufferDesc.RefreshRate.Denominator = 1;
    sd.Flags = DXGI_SWAP_CHAIN_FLAG_ALLOW_MODE_SWITCH; sd.BufferUsage = DXGI_USAGE_RENDER_TARGET_OUTPUT;
    sd.OutputWindow = hwnd; sd.SampleDesc.Count = 1; sd.Windowed = TRUE; sd.SwapEffect = DXGI_SWAP_EFFECT_DISCARD;
    UINT flags = 0;
#if defined(_DEBUG)
    flags |= D3D11_CREATE_DEVICE_DEBUG;
#endif
    D3D_FEATURE_LEVEL level{}; const D3D_FEATURE_LEVEL levels[] = { D3D_FEATURE_LEVEL_11_0, D3D_FEATURE_LEVEL_10_0 };
    if (D3D11CreateDeviceAndSwapChain(nullptr, D3D_DRIVER_TYPE_HARDWARE, nullptr, flags, levels, 2, D3D11_SDK_VERSION, &sd, &g_swapChain, &g_device, &level, &g_context) != S_OK) return false;
    CreateRenderTarget(); return true;
}
static void CleanupDeviceD3D() {
    CleanupRenderTarget(); if (g_swapChain) { g_swapChain->Release(); g_swapChain = nullptr; }
    if (g_context) { g_context->Release(); g_context = nullptr; } if (g_device) { g_device->Release(); g_device = nullptr; }
}
static LRESULT WINAPI WndProc(HWND hWnd, UINT msg, WPARAM wParam, LPARAM lParam) {
    if (ImGui_ImplWin32_WndProcHandler(hWnd, msg, wParam, lParam)) return true;
    switch (msg) {
    case WM_SIZE: if (g_device && wParam != SIZE_MINIMIZED) { CleanupRenderTarget(); g_swapChain->ResizeBuffers(0, (UINT)LOWORD(lParam), (UINT)HIWORD(lParam), DXGI_FORMAT_UNKNOWN, 0); CreateRenderTarget(); } return 0;
    case WM_DPICHANGED: { const RECT* suggested = reinterpret_cast<const RECT*>(lParam); SetWindowPos(hWnd, nullptr, suggested->left, suggested->top, suggested->right - suggested->left, suggested->bottom - suggested->top, SWP_NOZORDER | SWP_NOACTIVATE); return 0; }
    case WM_SYSCOMMAND: if ((wParam & 0xfff0) == SC_KEYMENU) return 0; break;
    case WM_DESTROY: PostQuitMessage(0); return 0;
    } return DefWindowProcW(hWnd, msg, wParam, lParam);
}

namespace UI {
static ImVec4 bg(0.055f, 0.063f, 0.078f, 1), panel(0.085f, 0.098f, 0.12f, 1), panel2(0.105f, 0.12f, 0.145f, 1), muted(0.45f, 0.50f, 0.58f, 1), white(0.91f, 0.93f, 0.96f, 1), accent(0.48f, 0.91f, 0.68f, 1);
static int active = -1, selected = 3; static float progress = 0.0f; static bool paused = false; static char search[2048] = "";
struct Sound { const char* name; const char* group; const char* duration; const char* key; ImVec4 color; const char* icon; };
static const std::array<Sound, 12> sounds{{
 {"Air horn", "MEMES", "0:02", "1", {0.96f,.42f,.35f,1}, "!"}, {"Vine boom", "MEMES", "0:03", "2", {.71f,.52f,.95f,1}, "V"}, {"Bruh", "MEMES", "0:01", "3", {.98f,.67f,.35f,1}, "B"}, {"Applause", "REACTIONS", "0:08", "4", {.98f,.78f,.36f,1}, "+"},
 {"Crowd gasp", "REACTIONS", "0:04", "5", {.37f,.73f,.95f,1}, "O"}, {"Sad trombone", "REACTIONS", "0:06", "6", {.47f,.69f,.94f,1}, "~"}, {"Level up", "GAMES", "0:02", "7", {.42f,.87f,.67f,1}, "^"}, {"Victory", "GAMES", "0:05", "8", {.97f,.55f,.47f,1}, "*"},
 {"Magic chime", "AMBIENCE", "0:03", "9", {.48f,.82f,.79f,1}, "*"}, {"Rain", "AMBIENCE", "0:12", "0", {.44f,.69f,.84f,1}, "~"}, {"Heartbeat", "AMBIENCE", "0:07", "-", {.95f,.44f,.58f,1}, "<3"}, {"Notification", "AMBIENCE", "0:01", "=", {.77f,.71f,.98f,1}, "o"}
}};
static ImU32 col(ImVec4 v) { return ImGui::ColorConvertFloat4ToU32(v); }
static void text(const char* s, ImVec4 c = white) { ImGui::TextColored(c, "%s", s); }
static void sectionLabel(const char* s) { ImGui::PushStyleColor(ImGuiCol_Text, muted); ImGui::TextUnformatted(s); ImGui::PopStyleColor(); }
static bool navItem(const char* icon, const char* label, bool selected) {
    ImVec2 p = ImGui::GetCursorScreenPos(); float w = ImGui::GetContentRegionAvail().x;
    ImGui::PushID(label); bool clicked = ImGui::InvisibleButton("nav", ImVec2(w, 38)); auto* d = ImGui::GetWindowDrawList();
    if (selected || ImGui::IsItemHovered()) d->AddRectFilled(p, ImVec2(p.x + w, p.y + 36), col(selected ? panel2 : ImVec4(panel.x + .025f,panel.y + .025f,panel.z + .025f,1)), 8);
    d->AddText(ImVec2(p.x + 12,p.y + 9), col(selected ? accent : muted), icon); d->AddText(ImVec2(p.x + 38,p.y + 9), col(selected ? white : ImVec4(.67f,.71f,.77f,1)), label);
    ImGui::PopID(); return clicked;
}
static bool categoryChip(const char* label, int i) {
    bool selected = g_selectedCategory == i; ImGui::PushStyleColor(ImGuiCol_Button, selected ? col(accent) : col(panel)); ImGui::PushStyleColor(ImGuiCol_ButtonHovered, selected ? col(accent) : col(panel2)); ImGui::PushStyleColor(ImGuiCol_Text, selected ? col(bg) : col(muted));
    ImGui::PushStyleVar(ImGuiStyleVar_FramePadding, ImVec2(15, 8)); bool hit = ImGui::Button(label); ImGui::PopStyleVar(); ImGui::PopStyleColor(3); if (hit) g_selectedCategory = i; return hit;
}
static bool soundCard(const Sound& s, int id, float width) {
    ImVec2 p = ImGui::GetCursorScreenPos(); float h = 143; ImGui::PushID(id); bool hit = ImGui::InvisibleButton("card", ImVec2(width,h)); bool hover=ImGui::IsItemHovered(); bool playing = active==id;
    auto* d=ImGui::GetWindowDrawList(); ImVec2 a(p.x,p.y), b(p.x+width,p.y+h);
    d->AddRectFilled(a,b,col(playing?ImVec4(panel2.x+.025f,panel2.y+.045f,panel2.z+.05f,1):hover?panel2:panel),10);
    d->AddRect(a,b,col(playing?s.color:ImVec4(.15f,.17f,.20f,1)),10.0f,1.0f,ImDrawFlags_None);
    d->AddRectFilled(a,ImVec2(b.x,p.y+3),col(s.color),10);
    d->AddRectFilled(ImVec2(p.x+15,p.y+17),ImVec2(p.x+51,p.y+53),col(ImVec4(s.color.x*.18f,s.color.y*.18f,s.color.z*.18f,1)),10);
    d->AddText(ImVec2(p.x+27,p.y+26),col(s.color),s.icon);
    d->AddText(ImVec2(p.x+15,p.y+67),col(white),s.name);
    d->AddText(ImVec2(p.x+15,p.y+92),col(muted),s.group);
    d->AddText(ImVec2(p.x+15,p.y+119),col(ImVec4(.38f,.43f,.50f,1)),s.duration);
    ImVec2 keySize=ImGui::CalcTextSize(s.key); d->AddRectFilled(ImVec2(b.x-keySize.x-24,p.y+17),ImVec2(b.x-12,p.y+41),col(ImVec4(.14f,.16f,.19f,1)),5); d->AddText(ImVec2(b.x-keySize.x-18,p.y+21),col(muted),s.key);
    d->AddCircleFilled(ImVec2(b.x-25,p.y+119),10,col(playing?s.color:ImVec4(.16f,.19f,.22f,1)));
    if(playing) { d->AddRectFilled(ImVec2(b.x-28,p.y+115),ImVec2(b.x-25,p.y+123),col(bg)); d->AddRectFilled(ImVec2(b.x-23,p.y+115),ImVec2(b.x-20,p.y+123),col(bg)); }
    else d->AddTriangleFilled(ImVec2(b.x-27,p.y+114),ImVec2(b.x-27,p.y+124),ImVec2(b.x-21,p.y+119),col(white));
    if(hit) active = playing ? -1 : id; ImGui::PopID(); return hit;
}
static void render() {
    static bool seekPending=false;
    ImGuiIO& io=ImGui::GetIO(); const float dpi=GetWindowDpi(g_mainHwnd)/96.0f; auto S=[dpi](float v){return v*dpi;};
    ImGuiStyle& style=ImGui::GetStyle(); style=g_baseStyle; style.ScaleAllSizes(dpi); style.FontScaleMain=dpi;
    ImGui::SetNextWindowPos(ImVec2(0,0)); ImGui::SetNextWindowSize(io.DisplaySize);
    ImGui::PushStyleVar(ImGuiStyleVar_WindowPadding,ImVec2(0,0)); ImGui::PushStyleVar(ImGuiStyleVar_WindowRounding,0);
    ImGui::Begin("Soundboard",nullptr,ImGuiWindowFlags_NoDecoration|ImGuiWindowFlags_NoMove|ImGuiWindowFlags_NoSavedSettings|ImGuiWindowFlags_NoBringToFrontOnFocus);
    ImGui::PopStyleVar(2); auto* draw=ImGui::GetWindowDrawList(); ImVec2 origin=ImGui::GetWindowPos(); ImVec2 size=ImGui::GetWindowSize(); draw->AddRectFilled(origin,ImVec2(origin.x+size.x,origin.y+size.y),col(ImVec4(.105f,.11f,.13f,1)));
    ImGui::PushStyleVar(ImGuiStyleVar_FrameRounding,S(6)); ImGui::PushStyleVar(ImGuiStyleVar_FramePadding,ImVec2(S(10),S(7)));

    // Compact title.
    ImGui::SetCursorPos(ImVec2(S(24),S(18))); ImGui::SetWindowFontScale(1.35f); ImGui::TextColored(white,"~  Soundboard"); ImGui::SetWindowFontScale(1.0f);

    // Search, collection filter and add button.
    ImGui::SetCursorPos(ImVec2(S(24),S(53))); ImGui::SetNextItemWidth(S(350)); ImGui::PushStyleColor(ImGuiCol_FrameBg,col(ImVec4(.075f,.078f,.09f,1))); ImGui::InputTextWithHint("##search","/   Search sounds...",search,sizeof(search)); ImGui::PopStyleColor();
    ImGui::SameLine(0,S(12)); std::vector<std::string> categoryNames; std::vector<const char*> categoryLabels; categoryNames.reserve(g_categories.size());
    for (const auto& c:g_categories) categoryNames.push_back(Utf8(c)); for (const auto& c:categoryNames) categoryLabels.push_back(c.c_str());
    ImGui::SetNextItemWidth(S(185)); if(categoryLabels.empty()){const char* all[]={"All"};ImGui::Combo("##category",&g_selectedCategory,all,1);}else {g_selectedCategory=(std::clamp)(g_selectedCategory,0,(int)categoryLabels.size()-1);ImGui::Combo("##category",&g_selectedCategory,categoryLabels.data(),(int)categoryLabels.size());}
    ImGui::SameLine(0,S(8));ImGui::PushStyleColor(ImGuiCol_Button,col(accent));ImGui::PushStyleColor(ImGuiCol_ButtonHovered,col(ImVec4(.58f,.96f,.76f,1)));if(ImGui::Button("+##create-category",ImVec2(S(38),ImGui::GetFrameHeight()))){g_categoryInput[0]='\0';g_categoryPopupOpen=true;ImGui::OpenPopup("Create category");}ImGui::PopStyleColor(2);if(ImGui::IsItemHovered())ImGui::SetTooltip("Create a category folder");

    ImGui::SetCursorPos(ImVec2(S(24),S(96))); ImGui::TextColored(muted,"Mic Device:"); ImGui::SameLine(0,S(10)); ImGui::SetNextItemWidth(S(430));
    std::vector<const char*> outputLabels;for(const auto& d:g_waveDevices)outputLabels.push_back(d.label.c_str());
    if(outputLabels.empty()){ImGui::BeginDisabled();const char* none[]={"No output devices found"};int noneIndex=0;ImGui::Combo("##device",&noneIndex,none,1);ImGui::EndDisabled();}
    else {g_micDevice=(std::clamp)(g_micDevice,0,(int)outputLabels.size()-1);if(ImGui::Combo("##device",&g_micDevice,outputLabels.data(),(int)outputLabels.size())){g_savedMicDeviceName=g_waveDevices[g_micDevice].name;SaveConfig();if(g_audioOpen){uint64_t at=CurrentAudioByte()*1000/g_waveFormat.nAvgBytesPerSec;paused=false;StartDecode(g_currentSource,at);}}}
    ImGui::SameLine(0,S(12)); ImGui::PushStyleColor(ImGuiCol_Button,col(ImVec4(.65f,.29f,.91f,1))); if(ImGui::Button("R",ImVec2(S(38),ImGui::GetFrameHeight()))){int old=g_micDevice;RefreshWaveDevices();ScanSounds();g_soundRefreshPending=false;if(g_audioOpen&&old!=g_micDevice){uint64_t at=CurrentAudioByte()*1000/g_waveFormat.nAvgBytesPerSec;paused=false;StartDecode(g_currentSource,at);}ImGui::SetTooltip("Refresh audio devices and sound files");} ImGui::PopStyleColor();

    float listY=S(145), bottomH=S(190), listH=(std::max)(S(120),size.y-listY-bottomH-S(12)), controlsY=listY+listH+S(10);

    // Draw the fixed transport first; the list child occupies only the area above it.
    draw->AddLine(ImVec2(origin.x+14,origin.y+controlsY),ImVec2(origin.x+size.x-14,origin.y+controlsY),col(ImVec4(.22f,.23f,.25f,1)));
    ImGui::SetCursorPos(ImVec2(S(24),controlsY+S(8))); ImGui::PushStyleColor(ImGuiCol_Button,col(ImVec4(.98f,.48f,.16f,1))); ImGui::PushStyleColor(ImGuiCol_ButtonHovered,col(ImVec4(1,.56f,.24f,1))); if(ImGui::Button(paused?">  Resume":"||  Pause",ImVec2(S(132),S(44)))&&g_audioOpen){if(paused){waveOutRestart(g_speakerRoute.handle);if(g_micRoute.handle)waveOutRestart(g_micRoute.handle);}else{waveOutPause(g_speakerRoute.handle);if(g_micRoute.handle)waveOutPause(g_micRoute.handle);}paused=!paused;g_wavePaused=paused;} ImGui::PopStyleColor(2);
    ImGui::SameLine(0,S(10)); ImGui::PushStyleColor(ImGuiCol_Button,col(ImVec4(.91f,.22f,.23f,1))); ImGui::PushStyleColor(ImGuiCol_ButtonHovered,col(ImVec4(1,.3f,.31f,1))); if(ImGui::Button("[]  Stop",ImVec2(S(132),S(44)))){++g_decodeGeneration;StopAudio();g_audioPositionMs=0;g_audioLengthMs=0;g_playbackState=L"Stopped";active=-1;paused=false;progress=0;} ImGui::PopStyleColor(2);
    ImGui::SameLine(0,S(10)); ImGui::PushStyleColor(ImGuiCol_Button,col(g_looping?ImVec4(.34f,.38f,.95f,1):ImVec4(.24f,.25f,.28f,1))); ImGui::PushStyleColor(ImGuiCol_ButtonHovered,col(g_looping?ImVec4(.43f,.47f,1,1):ImVec4(.32f,.34f,.38f,1))); if(ImGui::Button(g_looping?"Loop: On":"Loop: Off",ImVec2(S(106),S(44)))){g_looping=!g_looping;SaveConfig();} ImGui::PopStyleColor(2);
    ImGui::SameLine(0,S(18)); ImGui::SetCursorPosY(controlsY+S(23)); ImGui::TextColored(muted,Utf8(g_playbackState).c_str());
    auto timeText=[](unsigned ms){char b[24]{};unsigned sec=ms/1000;std::snprintf(b,sizeof(b),"%u:%02u",sec/60,sec%60);return std::string(b);};
    if(!seekPending)progress=g_audioLengthMs?(float)(100.0*g_audioPositionMs/g_audioLengthMs):0;
    ImGui::SetCursorPos(ImVec2(S(26),controlsY+S(58))); ImGui::TextColored(muted,"%s",timeText(g_audioPositionMs).c_str()); ImGui::SameLine(0,S(8)); ImGui::PushItemWidth(size.x-S(120)); bool seekChanged=ImGui::SliderFloat("##seek",&progress,0,100," ");if(seekChanged&&g_audioOpen&&g_audioLengthMs>0)seekPending=true;bool seekActive=ImGui::IsItemActive();if(seekPending&&!seekActive&&g_audioOpen&&g_audioLengthMs>0){uint64_t at=(uint64_t)(g_audioLengthMs*progress/100.0f);paused=false;StartDecode(g_currentSource,at);seekPending=false;}if(!seekActive&&!seekPending)progress=g_audioLengthMs?(float)(100.0*g_audioPositionMs/g_audioLengthMs):0;ImGui::PopItemWidth(); ImGui::SameLine(0,S(8)); ImGui::TextColored(muted,"%s",timeText(g_audioLengthMs).c_str());
    ImGui::SetCursorPos(ImVec2(S(28),controlsY+S(101))); ImGui::TextColored(white,"Vol"); ImGui::SameLine(0,S(10)); ImGui::PushItemWidth(S(185)); if(ImGui::SliderFloat("##volume",&g_masterVolume,0,100,"%.0f%%"))SaveConfig(); ImGui::PopItemWidth(); SetRouteVolume(g_speakerRoute,g_masterVolume); ImGui::SameLine(0,S(14)); ImGui::TextColored(white,"Mic"); ImGui::SameLine(0,S(8)); ImGui::PushItemWidth(S(155)); if(ImGui::SliderFloat("##mic",&g_micVolume,0,100,"%.0f%%"))SaveConfig(); ImGui::PopItemWidth(); if(!g_micSharesSpeaker)SetRouteVolume(g_micRoute,g_micVolume);
    ImGui::SameLine(0,S(24)); ImGui::PushStyleColor(ImGuiCol_Button,col(ImVec4(.13f,.72f,.39f,1))); if(ImGui::Button("Import"))ImportAudioFiles(); ImGui::PopStyleColor(); ImGui::SameLine(0,S(6)); ImGui::BeginDisabled(!g_dependenciesReady||g_taskActive); ImGui::PushStyleColor(ImGuiCol_Button,col(ImVec4(.63f,.29f,.91f,1))); if(ImGui::Button("URL")){g_urlPopupOpen=true;ImGui::OpenPopup("Download audio from URL");} ImGui::PopStyleColor(); ImGui::EndDisabled(); ImGui::SameLine(0,S(6)); ImGui::PushStyleColor(ImGuiCol_Button,col(ImVec4(.91f,.22f,.23f,1))); if(ImGui::Button("Delete"))g_playbackState=L"Files are kept in your Sounds folder"; ImGui::PopStyleColor();
    if(ImGui::BeginPopupModal("Download audio from URL",&g_urlPopupOpen,ImGuiWindowFlags_AlwaysAutoResize)){
        ImGui::TextWrapped("Paste a supported audio or video page URL. The download will go into the currently selected category.");
        ImGui::SetNextItemWidth(S(420));ImGui::InputTextWithHint("##media-url","https://...",g_urlInput,sizeof(g_urlInput),ImGuiInputTextFlags_EnterReturnsTrue);
        if(ImGui::Button("Download",ImVec2(S(120),S(34)))){const std::wstring url=FromUtf8(g_urlInput);fs::path destination=g_soundsRoot;if(g_selectedCategory>0&&g_selectedCategory<(int)g_categories.size()&&g_categories[g_selectedCategory]!=L"Uncategorized")destination/=g_categories[g_selectedCategory];if(StartUrlDownload(url,destination)){g_urlInput[0]='\0';ImGui::CloseCurrentPopup();g_urlPopupOpen=false;}else g_playbackState=L"Enter a valid HTTP or HTTPS URL";}
        ImGui::SameLine();if(ImGui::Button("Cancel",ImVec2(S(100),S(34)))){ImGui::CloseCurrentPopup();g_urlPopupOpen=false;}ImGui::EndPopup();
    }
    if(ImGui::BeginPopupModal("Create category",&g_categoryPopupOpen,ImGuiWindowFlags_AlwaysAutoResize|ImGuiWindowFlags_NoSavedSettings)){
        ImGui::TextWrapped("Create a folder inside your Sounds folder. The new category will be selected for imports and URL downloads.");
        ImGui::SetNextItemWidth(S(320));bool submit=ImGui::InputTextWithHint("##category-name","Category name",g_categoryInput,sizeof(g_categoryInput),ImGuiInputTextFlags_EnterReturnsTrue);
        if(submit&&CreateCategory(FromUtf8(g_categoryInput))){g_categoryPopupOpen=false;ImGui::CloseCurrentPopup();}
        if(ImGui::Button("Create",ImVec2(S(110),S(34)))){if(CreateCategory(FromUtf8(g_categoryInput))){g_categoryPopupOpen=false;ImGui::CloseCurrentPopup();}}
        ImGui::SameLine();if(ImGui::Button("Cancel",ImVec2(S(100),S(34)))){g_categoryPopupOpen=false;ImGui::CloseCurrentPopup();}ImGui::EndPopup();
    }
    ImGui::SetCursorPos(ImVec2(size.x*.38f,size.y-S(20))); ImGui::TextColored(muted,"© 2026 SimbaTheCat - MIT Licensed");

    // Dense, scrollable full-width sound list above the fixed controls.
    ImGui::SetCursorPos(ImVec2(S(14),listY)); ImGui::BeginChild("sound-list",ImVec2(size.x-S(28),listH),true,ImGuiWindowFlags_NoBackground);
    ImGui::PushStyleVar(ImGuiStyleVar_FramePadding,ImVec2(S(9),S(3))); ImGui::PushStyleVar(ImGuiStyleVar_ItemSpacing,ImVec2(S(8),S(1)));
    const bool searching=search[0]!='\0';for(int i=0;i<(int)g_audioFiles.size();++i){const auto& file=g_audioFiles[i];if(!searching&&g_selectedCategory>0&&file.category!=g_categories[g_selectedCategory])continue;if(searching&&!ContainsCaseInsensitiveUtf8(file.display,search))continue;ImGui::PushID(i);bool isSelected=selected==i;if(ImGui::Selectable(file.display.c_str(),isSelected,ImGuiSelectableFlags_SpanAllColumns|ImGuiSelectableFlags_AllowDoubleClick,ImVec2(0,S(20)))){selected=i;if(ImGui::IsMouseDoubleClicked(ImGuiMouseButton_Left)){active=i;paused=false;progress=0;StartDecode(file.path);}}auto* dl=ImGui::GetWindowDrawList();ImVec2 a=ImGui::GetItemRectMin(),b=ImGui::GetItemRectMax();dl->AddLine(ImVec2(a.x,a.y+S(20)),ImVec2(b.x,a.y+S(20)),col(ImVec4(.28f,.29f,.31f,1)));ImGui::PopID();}
    ImGui::PopStyleVar(2); ImGui::EndChild();
    ImGui::PopStyleVar(2); ImGui::End();
    const bool taskActive=g_taskActive.load(),taskFailed=g_taskFailed.load();if(taskActive||taskFailed){
        auto elapsed=std::chrono::duration_cast<std::chrono::seconds>(std::chrono::steady_clock::now()-g_taskStartedAt).count();const float taskDpi=GetWindowDpi(g_mainHwnd)/96.0f;const char* title=g_taskIsDependency?(g_dependenciesReady?"Dependency update notice":"Downloading dependencies"):"Downloading audio";
        ImGui::SetNextWindowPos(ImVec2(io.DisplaySize.x*.5f,io.DisplaySize.y*.5f),ImGuiCond_Always,ImVec2(.5f,.5f));ImGui::SetNextWindowSize(ImVec2(0,0));ImGui::Begin(title,nullptr,ImGuiWindowFlags_AlwaysAutoResize|ImGuiWindowFlags_NoCollapse|ImGuiWindowFlags_NoSavedSettings|ImGuiWindowFlags_NoMove);
        ImGui::TextWrapped("%s",Utf8(GetTaskMessage()).c_str());float taskProgress=g_taskProgress.load();if(taskProgress<0.0f)taskProgress=(float)std::fmod(std::chrono::duration<double>(std::chrono::steady_clock::now()-g_taskStartedAt).count(),1.0);char overlay[64]{};if(g_taskProgress.load()>=0.0f)std::snprintf(overlay,sizeof(overlay),"%.0f%%",taskProgress*100.0f);else std::snprintf(overlay,sizeof(overlay),"Working...");ImGui::ProgressBar(taskProgress,ImVec2(420.0f*taskDpi,0),overlay);
        ImGui::Text("Elapsed: %lld:%02lld",(long long)(elapsed/60),(long long)(elapsed%60));if(taskFailed){if(g_taskIsDependency&&ImGui::Button("Retry")){g_taskFailed=false;StartDependencyCheck();}if(g_taskIsDependency)ImGui::SameLine();if(ImGui::Button("Close"))g_taskFailed=false;}ImGui::End();
    }
}
}

int WINAPI wWinMain(HINSTANCE hInstance,HINSTANCE, PWSTR,int) {
    ImGui_ImplWin32_EnableDpiAwareness();
    wchar_t executablePath[MAX_PATH]{};
    GetModuleFileNameW(nullptr, executablePath, MAX_PATH);
    const fs::path executableDirectory=fs::path(executablePath).parent_path();
    const int dependencyConsent=MessageBoxW(nullptr,L"Soundboard needs FFmpeg and yt-dlp for audio playback and URL downloads. Check for updates and download or install dependencies now?\n\nChoose No to close Soundboard.",L"Soundboard - Dependencies",MB_YESNO|MB_ICONQUESTION|MB_DEFBUTTON2);
    if(dependencyConsent!=IDYES)return 0;
    if(!InitializeAppFolders(executableDirectory)){MessageBoxW(nullptr,L"Could not create the Soundboard folders under Documents.",L"Soundboard",MB_OK|MB_ICONERROR);return 1;}
    wchar_t windowsPath[MAX_PATH]{};
    GetWindowsDirectoryW(windowsPath, MAX_PATH);
    const fs::path windowsFontDirectory = fs::path(windowsPath) / L"Fonts";
    const fs::path bundledFontDirectory = g_fontDirectory;
    WNDCLASSEXW wc{sizeof(wc),CS_CLASSDC,WndProc,0,0,hInstance,nullptr,nullptr,nullptr,nullptr,L"SoundBoardWindow",nullptr}; RegisterClassExW(&wc);
    HWND hwnd=CreateWindowW(wc.lpszClassName,L"Soundboard",WS_OVERLAPPEDWINDOW,100,100,880,600,nullptr,nullptr,wc.hInstance,nullptr);
    g_mainHwnd=hwnd;
    if(!CreateDeviceD3D(hwnd)){CleanupDeviceD3D();UnregisterClassW(wc.lpszClassName,wc.hInstance);return 1;}
    LoadConfig();RefreshWaveDevices();ScanSounds();
    ShowWindow(hwnd,SW_SHOWDEFAULT);UpdateWindow(hwnd);const UINT initialDpi=GetWindowDpi(hwnd);SetWindowPos(hwnd,nullptr,100,100,MulDiv(880,initialDpi,96),MulDiv(600,initialDpi,96),SWP_NOZORDER|SWP_NOACTIVATE);IMGUI_CHECKVERSION();ImGui::CreateContext();ImGui::StyleColorsDark();
    ImGuiIO& io=ImGui::GetIO();io.IniFilename=nullptr;ImFontGlyphRangesBuilder glyphBuilder,fallbackGlyphBuilder;glyphBuilder.AddRanges(io.Fonts->GetGlyphRangesDefault());
    auto addFallbackText=[&](const std::string& text){int count=MultiByteToWideChar(CP_UTF8,0,text.data(),(int)text.size(),nullptr,0);if(count<=0)return;std::wstring wide(count,L'\0');MultiByteToWideChar(CP_UTF8,0,text.data(),(int)text.size(),wide.data(),count);for(int i=0;i<count;++i){uint32_t cp=wide[i];if(cp>=0xD800&&cp<=0xDBFF&&i+1<count&&wide[i+1]>=0xDC00&&wide[i+1]<=0xDFFF){cp=0x10000+((cp-0xD800)<<10)+(wide[++i]-0xDC00);}if(cp>=0x2000)fallbackGlyphBuilder.AddChar((ImWchar)cp);}};
    for(const auto& file:g_audioFiles){glyphBuilder.AddText(file.display.c_str());addFallbackText(file.display);}for(const auto& category:g_categories){std::string utf8=Utf8(category);glyphBuilder.AddText(utf8.c_str());addFallbackText(utf8);}
    static ImVector<ImWchar> glyphRanges,fallbackGlyphRanges;glyphBuilder.BuildRanges(&glyphRanges);fallbackGlyphBuilder.BuildRanges(&fallbackGlyphRanges);
    ImFontConfig fontConfig{};fontConfig.OversampleH=2;fontConfig.OversampleV=2;
    auto addFontFile=[&](const fs::path& directory, const wchar_t* filename, ImFontConfig* config, const ImWchar* ranges) {
        const std::string path=Utf8((directory/filename).wstring());
        return io.Fonts->AddFontFromFileTTF(path.c_str(),16.0f,config,ranges);
    };
    ImFont* uiFont=addFontFile(windowsFontDirectory,L"segoeui.ttf",&fontConfig,glyphRanges.Data);
    if(!uiFont)uiFont=addFontFile(bundledFontDirectory,L"NotoSans.ttf",&fontConfig,glyphRanges.Data);
    if(uiFont){
        fontConfig.MergeMode=true;
        const wchar_t* windowsFallbacks[]={L"seguisym.ttf",L"msgothic.ttc",L"msyh.ttc",L"seguiemj.ttf"};
        for(const wchar_t* filename:windowsFallbacks)addFontFile(windowsFontDirectory,filename,&fontConfig,fallbackGlyphRanges.Data);
        addFontFile(bundledFontDirectory,L"NotoSansSymbols2.ttf",&fontConfig,fallbackGlyphRanges.Data);
        addFontFile(bundledFontDirectory,L"NotoSansJP.ttf",&fontConfig,fallbackGlyphRanges.Data);
        addFontFile(bundledFontDirectory,L"NotoSansSC.ttf",&fontConfig,fallbackGlyphRanges.Data);
        addFontFile(bundledFontDirectory,L"NotoEmoji.ttf",&fontConfig,fallbackGlyphRanges.Data);
        fontConfig.MergeMode=false;
        io.FontDefault=uiFont;
    }
    ImGuiStyle& st=ImGui::GetStyle(); st.WindowBorderSize=0; st.WindowRounding=0; st.FrameRounding=7; st.GrabRounding=7; st.ScrollbarRounding=8; st.ItemSpacing=ImVec2(8,8); st.Colors[ImGuiCol_WindowBg]=UI::bg; st.Colors[ImGuiCol_Text]=UI::white; st.Colors[ImGuiCol_Border]=ImVec4(.17f,.19f,.22f,1); st.Colors[ImGuiCol_FrameBg]=UI::panel; g_baseStyle=st;
    ImGui_ImplWin32_Init(hwnd);ImGui_ImplDX11_Init(g_device,g_context);StartSoundFolderWatcher();StartDependencyCheck();
    MSG startupMsg{}; while(PeekMessage(&startupMsg,nullptr,0,0,PM_REMOVE)){TranslateMessage(&startupMsg);DispatchMessage(&startupMsg);}
    bool done=false;
    while(!done){MSG msg;while(PeekMessage(&msg,nullptr,0,0,PM_REMOVE)){TranslateMessage(&msg);DispatchMessage(&msg);if(msg.message==WM_QUIT)done=true;}if(done)break;
      if(g_soundRefreshPending.exchange(false))ScanSounds();if(g_urlDownloadFinished.exchange(false)&&g_urlDownloadSucceeded.load()){ScanSounds();g_playbackState=L"Downloaded into the selected category";}UpdateAudio();ImGui_ImplDX11_NewFrame();ImGui_ImplWin32_NewFrame();ImGui::NewFrame();UI::render();ImGui::Render();const float clear[]={UI::bg.x,UI::bg.y,UI::bg.z,UI::bg.w};g_context->OMSetRenderTargets(1,&g_mainRTV,nullptr);g_context->ClearRenderTargetView(g_mainRTV,clear);ImGui_ImplDX11_RenderDrawData(ImGui::GetDrawData());g_swapChain->Present(1,0);}
    StopSoundFolderWatcher();SaveConfig();++g_decodeGeneration;StopAudio();if(g_decodeThread.joinable())g_decodeThread.detach();if(g_dependencyThread.joinable())g_dependencyThread.join();if(g_urlDownloadThread.joinable())g_urlDownloadThread.join();ImGui_ImplDX11_Shutdown();ImGui_ImplWin32_Shutdown();ImGui::DestroyContext();CleanupDeviceD3D();DestroyWindow(hwnd);UnregisterClassW(wc.lpszClassName,wc.hInstance);return 0;
}
