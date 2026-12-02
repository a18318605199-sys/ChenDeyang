
(() => {
'use strict';
const modelDownloads=new Map();
function fetchModelBytes(url){
 if(!modelDownloads.has(url)){
  const task=fetch(url).then(r=>{if(!r.ok)throw new Error('Model download failed: '+url+' (HTTP '+r.status+')');return r.arrayBuffer();}).then(bytes=>{const v=new Uint8Array(bytes);if(v.length<12||v[0]!==103||v[1]!==108||v[2]!==84||v[3]!==70||new DataView(bytes).getUint32(8,true)!==v.length)throw new Error('Invalid or incomplete GLB: '+url+' — upload the complete assets/models folder.');return bytes;}).catch(error=>{throw new Error(url+': '+(error?.message||error));});
  modelDownloads.set(url,task);task.catch(()=>modelDownloads.delete(url));
 }
 return modelDownloads.get(url);
}
async function takeModelBytes(url){try{return await fetchModelBytes(url);}finally{modelDownloads.delete(url);}}
const $=id=>document.getElementById(id);const viewport=$('viewport'),canvas=$('gameCanvas');
const W=15.2,D=8.7,HALF_W=W/2,HALF_D=D/2,DIG_RADIUS=.62,SURFACE_Y=.18;
let DUCK_X=0,DUCK_Z=0,lastDuckBurialX=null,lastDuckBurialZ=null;
const SOIL_LAYER_COUNT=5,SOIL_LAYER_STEP=.36,SOIL_SPACING=.33;
const PIT_BOTTOM_Y=SURFACE_Y-SOIL_LAYER_COUNT*SOIL_LAYER_STEP-.30;
let THREE=null,renderer=null,scene=null,camera=null,raycaster=null,groundPlane=null,pointerNdc=null,pointerHitPoint=null,tool=null,brushRing=null,duck=null,duckTemplate=null,shardTemplate=null,loader=null;
// Bedroom cutscene bridge: export the Level-1 duck as a neutral Object3D JSON snapshot.
// The excavation game uses Three.js r147 while the bedroom scene uses r160. Passing
// live r147 Mesh/Material objects into the r160 renderer can break at runtime even
// though both scripts pass syntax checks. ObjectLoader rebuilds the hierarchy using
// the bedroom scene's own r160 classes and resources.
window.__serializeSuisuiDuckForBedroom=()=>{
 const source=duckTemplate||duck;
 if(!source||typeof source.toJSON!=='function')return null;
 try{return source.toJSON();}
 catch(error){console.warn('Could not serialize the Level-1 duck for the bedroom scene; a safe built-in duck will be used.',error);return null;}
};
// Level 2 keeps the excavation scene intact and swaps only the visible scene group.
let currentLevel=1,level1SceneSnapshot=null,level1SceneBackground=null,level1SceneFog=null,level1CameraPose=null;
const levelCoverSnapshots={1:null,2:null,3:null};
function loadCachedLevelCovers(){
 // Preserve scene thumbnails for all playable levels. Level 3 is captured from its native Three.js scene.
 [1,2,3].forEach(level=>{try{const cached=localStorage.getItem('suisuiLevelCover_'+level);if(cached&&cached.startsWith('data:image/'))levelCoverSnapshots[level]=cached;}catch(_){}});
}
function saveLevelCoverSnapshot(level,data){
 levelCoverSnapshots[level]=data;
 try{if(data&&data.startsWith('data:image/'))localStorage.setItem('suisuiLevelCover_'+level,data);}catch(_){/* Storage may be disabled or full; in-memory cover remains available. */}
}
let roomRoot=null,ritualDuck=null,ritualLidGroup=null,ritualCavityDisk=null,ritualHerbBed=null,ritualIncenseStick=null,ritualGlow=null,ritualFlameGroup=null,ritualScrollTexture=null,ritualGuideMarker=null,ritualGuideMarkerRing=null,ritualGuideMarkerArrow=null,ritualSpiceLabelAnchor=null,ritualCharcoalLabelAnchor=null;
let ritualStep=0,ritualLidOpen=false,ritualSpicesAdded=false,ritualSpiceAddedCount=0,ritualIgnited=false,ritualBusy=false,ritualSpiceSelected=false,ritualIncenseSelected=false;
let ritualOpeningY=.8,ritualDuckScale=.84,ritualBeakLocal=null,ritualLidAnimation=null,ritualSpiceMeshes=[],ritualSpiceHomes=[],ritualSpiceFlights=[],ritualIncenseStickHome=null,ritualIncenseFlight=null,ritualSmokeParticles=[],ritualSmokeTexture=null,ritualSmokeSpawnTimer=0,ritualCompletionTimer=0,ritualBedCutsceneStarted=false,ritualNoticeTimer=0;
let ritualPointerDown=null,ritualDrag=null,ritualHandEngine=null,ritualHandStream=null,ritualHandRAF=0,ritualHandEnabled=false,ritualHandProcessing=false,ritualHandPinching=false,ritualHandLastPoint=null,ritualHandLastActionAt=0,ritualHandCtx=null,ritualRoomMaterials=null;
let ritualHandAssetsBase=null,ritualHandLastInferenceAt=0,ritualHandInferenceInterval=38,ritualHandPinchOnFrames=0,ritualHandPinchOffFrames=0,ritualHandLostFrames=0,ritualHandSmoothedPoint=null,ritualHandGripBasis=null,ritualHandVisualPoint=null,ritualHandVisualAt=0,ritualHandVStartAt=0,ritualHandVTriggered=false,ritualHandLastStatus='';
// Level 2 palm gesture: debounce five extended fingers and latch each lid crossing.
let ritualFistFrames=0,ritualFistReleaseFrames=0,ritualFistTriggered=false,ritualFistSmoothPoint=null;
const RITUAL_TABLE_TOP=1.30;
// The lid and dark grey spacer layer retain their shared 0.04 world-space adjustment.
// The lid alone is lowered by a cumulative 0.16 world-space scene units and shifted 0.04 units left; the bowl group scale is 0.74.
const RITUAL_LID_SEAT_OFFSET=-.055-.04/.74;
const RITUAL_LID_ONLY_OFFSET=-.16/.74;
const RITUAL_LID_X_OFFSET=-.04/.74;
function ritualLidBaseY(){return ritualOpeningY+.020+RITUAL_LID_SEAT_OFFSET+RITUAL_LID_ONLY_OFFSET;}

let dragging=false,lastPoint=null,toolYaw=0,duckFound=false,duckWelcomePending=false,nearDuckRemoved=0,removedCount=0,nudgedCount=0,lastPatchPoint=null;
let cameraStream=null,cameraRunning=false,mirrorCorrection=true,detector=null,markerFound=false,lastCameraPoint=null,lastDetectAt=0;
let level1MarkerWorker=null,level1MarkerWorkerReady=false,level1MarkerWorkerBusy=false,level1MarkerWorkerInitPromise=null,cameraTrackingEpoch=0;
let cameraWorldTarget=null,cameraWorldSmoothed=null,cameraScreenTarget=null,cameraScreenSmoothed=null,cameraLastSeenAt=0,cameraLastDigAt=0,cameraOverlayLastClearedAt=0;
const soil=[],shards=[],debris=[],dust=[],patches=[],soilColumns=[];const activePhysicsShards=new Set();let shardFloorRevision=-1;
let soilGrid=[],soilNX=0,soilNZ=0,soilStartX=0,soilStartZ=0,soilGeos=[],soilDummy=null,soilInstances=[];
let terrainTiles=null,terrainDummy=null,terrainTileGeo=null;
let collectedCount=0,collectionTray=null,collectionTrayLabel=null;
let discoveryMarker=null;
let measuringScaleGroup=null; // Hidden during the close-up artifact-cleaning sequence.
let duckDisplay={x:0,z:0,y:0,standTop:0,label:null},duckAtPedestal=false;
// First-level artifact conservation / soft-brush interaction.
let duckCleaningMode=false,duckCleanReady=false,duckCleaningPointerDown=false,duckCleaningFinishing=false; let duckCleaningCameraTargetRoot=null,duckCleaningCameraTargetSince=0,duckCleaningCameraLastCleanAt=0;
let duckDirtGroup=null,duckDirtMeshes=[],duckCleaningClodMarkers=[],duckCleaningMarkGroup=null,duckCleaningMarkGeometry=null,duckCleaningMarkMaterial=null,duckCleaningBrush=null,duckCleaningBrushTargetPosition=null,duckCleaningBrushTargetQuaternion=null,duckCleaningBrushLastHitAt=0,duckCleaningLastRaycastAt=0,duckCleaningCameraHome=null,duckCleaningCameraTween=null;
let duckCleaningOverlays=[],duckCleaningOverlayByMesh=new Map(),duckCleaningOriginalMeshes=[],duckCleaningInitialAlpha=0,duckCleaningLastProgressAt=0;
let duckCleaningLastBrushPoint=null,duckCleaningLastBrushAt=0,duckCleaningLastUVPoint=null,duckCleaningLastUVMesh=null,duckCleaningLastWorldPoint=null;
let duckCleaningFrontMeshes=[],duckCleaningFrontUVByMesh=new Map();const DUCK_CLEANING_UV_GRID=192;const DUCK_CLEANING_TARGET_CLODS=6;
let duckCleaningProgressCells=0,duckCleaningProgressTarget=1,duckCleaningTotalSpots=0,duckCleaningRemovedSpots=0;
let duckCleaningDirtBuildToken=0,duckCleaningDirtBuilding=false,duckCleaningDirtBuildFailed=false;
let duckCleaningReturnStart=0,duckCleaningReturnFrom=null,duckCleaningReturnTo=null,duckCleaningDustParticles=[],duckCleaningFallingClods=[];
let viewerRenderer=null,viewerScene=null,viewerCamera=null,viewerModel=null,viewerYaw=.52,viewerPitch=.12,viewerDistance=3.1,viewerDragging=false,viewerLastX=0,viewerLastY=0;
let viewerFitDistance=3.1,viewerMinDistance=1.65,viewerMaxDistance=6.5,viewerActiveArtifact=null;
const MAX_TRAY_DISPLAY=5;
const soilDynamicMaterials=new Map();let lastDust=0,lastPatchAt=0,raf=0;let normalShardHintShown=false;const SPECIAL_COLLECTIBLE_COUNT=5;
const PORCELAIN_ARTIFACT_COUNT=5;const porcelainArtifacts=[];const bundledPorcelainTemplates=new Map();
const dirtySoilBatches=new Set(),dirtyShardBatches=new Set(),ordinaryShardBatches=[],dirtyTerrainColumns=new Set();let shardMatrixDummy=null,dustGeometry=null,patchGeometry=null,terrainDirty=false,terrainRevision=0;let lastProgressAt=0,lastStatusAt=0,lastStatusText='';
async function waitForBedroomCutsceneModule(timeoutMs=30000){
 if(window.suisuiLoadBedroomModule)window.suisuiLoadBedroomModule().catch(()=>{});
 const started=performance.now();
 while(typeof window.playSuisuiBedCutscene!=='function'){
  if(window.__suisuiBedCutsceneModuleError)throw new Error(window.__suisuiBedCutsceneModuleError);
  if(performance.now()-started>timeoutMs)throw new Error('Bedroom animation module did not finish loading. Check access to the Three.js CDN and refresh the page.');
  await new Promise(resolve=>setTimeout(resolve,120));
 }
 return window.playSuisuiBedCutscene;
}
const SHOVEL_MARKER_BITS='1000010000100001000010000';
// Brush ID3 is a separate, rotation-aware 5x5 codeword (0x183a01).
const BRUSH_MARKER_BITS='0000110000011101000000001';
function markerSVG(bits){let s='<svg xmlns="http://www.w3.org/2000/svg" width="150mm" height="150mm" viewBox="0 0 15 15"><rect width="15" height="15" fill="#fff"/><rect x="4" y="4" width="7" height="7" fill="#000"/>';for(let i=0;i<bits.length;i++)if(bits[i]==='1')s+=`<rect x="${5+i%5}" y="${5+Math.floor(i/5)}" width="1" height="1" fill="#fff"/>`;return s+'</svg>';}
const MARKER_SVG=markerSVG(SHOVEL_MARKER_BITS);
const BRUSH_MARKER_SVG=markerSVG(BRUSH_MARKER_BITS);
const BUNDLED_DUCK_GLB_BASE64 = 'assets/models/bundled-duck-glb-base64.glb'.replace(/\s/g, '');
const BUNDLED_PORCELAIN_GLB_GZIP_BASE64={
 zhengdeBowl:'assets/models/zhengdebowl.glb',
 xuandePeacockCup:'assets/models/xuandepeacockcup.glb',
 chenghuaGreenBox:'assets/models/chenghuagreenbox.glb',
 yongleWaterdrop:'assets/models/yonglewaterdrop.glb'
};

function toast(t){const e=$('toast');e.textContent=t;e.classList.add('show');clearTimeout(toast.t);toast.t=setTimeout(()=>e.classList.remove('show'),2200)}
function status(t,force=false){const now=performance.now();if(!force&&(t===lastStatusText||now-lastStatusAt<110))return;lastStatusAt=now;lastStatusText=t;$('actionStatus').textContent=t}
function loadScript(url){return new Promise((resolve,reject)=>{const s=document.createElement('script');s.src=url;s.async=true;s.onload=()=>resolve(url);s.onerror=()=>{s.remove();reject(new Error('Unable to load '+url))};document.head.appendChild(s)})}
async function loadFirst(urls){let error;for(const u of urls){try{return await loadScript(u)}catch(e){error=e}}throw error||new Error('Failed to load scripts')}
// v16: load only the user's dedicated Level 3 guide GLB from inside the game scope.
const LEVEL3_CUSTOM_GUIDE_GLB_BASE64='assets/models/level3-custom-guide-glb-base64.glb';
let level3CustomGuideLoadPromise=null;
function loadLevel3CustomGuideModel(){
 if(window.level3CustomGuideTemplate)return Promise.resolve(window.level3CustomGuideTemplate);
 if(level3CustomGuideLoadPromise)return level3CustomGuideLoadPromise;
 level3CustomGuideLoadPromise=new Promise(async (resolve,reject)=>{
  if(!THREE||!loader){reject(new Error('Three.js GLTF/Draco loader is not ready.'));return;}
  try{
   const bytes=await takeModelBytes(LEVEL3_CUSTOM_GUIDE_GLB_BASE64);
   loader.parse(bytes,'',gltf=>{
    try{
     if(!gltf||!gltf.scene)throw new Error('The uploaded Level 3 GLB has no scene.');
     gltf.scene.updateMatrixWorld(true);
     const authoredRoot=gltf.scene.getObjectByName('lux_root')||gltf.scene;
     const model=authoredRoot.clone(true);
     model.name='User supplied Level 3 guide · 第三关引导员.glb';
     model.traverse(node=>{
      if(!node.isMesh)return;
      node.castShadow=false;node.receiveShadow=false;
      const materials=Array.isArray(node.material)?node.material:[node.material];
      materials.forEach(material=>{if(material){material.side=THREE.DoubleSide;material.needsUpdate=true;}});
     });
     model.updateMatrixWorld(true);
     window.level3CustomGuideTemplate=model;
     window.level3CustomGuideLoadError=null;
     resolve(model);
    }catch(error){reject(error);}
   },reject);
  }catch(error){reject(error);}
 }).catch(error=>{
  level3CustomGuideLoadPromise=null;
  window.level3CustomGuideLoadError=error;
  console.error('The uploaded Level 3 guide GLB failed to load; no default guide will be substituted.',error);
  throw error;
 });
 return level3CustomGuideLoadPromise;
}
window.loadLevel3CustomGuideModel=loadLevel3CustomGuideModel;

async function boot(){
 // Only level 1 assets are requested before the map is ready. Network transfer overlaps engine loading.
 const firstModels=[BUNDLED_DUCK_GLB_BASE64,...Object.values(BUNDLED_PORCELAIN_GLB_GZIP_BASE64),LEVEL3_OFFERING_GLB_GZIP_BASE64.censer,LEVEL1_SHOVEL_ASSET_B64,LEVEL1_BRUSH_ASSET_B64];
 firstModels.forEach(url=>fetchModelBytes(url).catch(()=>{}));
 $('loadError').classList.add('show');$('loadError').innerHTML='Loading 3D engine…<br><small>Internet access is required on first launch.</small>';
 try{
  // Use one matching Three.js release for both core and the legacy global GLTFLoader.
  // examples/js was removed in r148, so r149 core cannot load this legacy non-module loader path.
  await loadFirst(['https://cdn.jsdelivr.net/npm/three@0.147.0/build/three.min.js','https://unpkg.com/three@0.147.0/build/three.min.js','https://cdnjs.cloudflare.com/ajax/libs/three.js/r147/three.min.js']);THREE=window.THREE;
  if(!THREE)throw new Error('Three.js failed to initialize');
  try{
   await loadFirst(['https://cdn.jsdelivr.net/npm/three@0.147.0/examples/js/loaders/GLTFLoader.js','https://unpkg.com/three@0.147.0/examples/js/loaders/GLTFLoader.js']);
   loader=THREE.GLTFLoader?new THREE.GLTFLoader():null;
   if(!loader)throw new Error('The GLTFLoader script loaded, but THREE.GLTFLoader is unavailable');
   // Draco-compressed GLBs are common. Register the matching r147 legacy decoder when available.
   let dracoReady=false;
   try{
    await loadFirst(['https://cdn.jsdelivr.net/npm/three@0.147.0/examples/js/loaders/DRACOLoader.js','https://unpkg.com/three@0.147.0/examples/js/loaders/DRACOLoader.js']);
    if(THREE.DRACOLoader){
     let decoderError;
     for(const path of ['https://cdn.jsdelivr.net/npm/three@0.147.0/examples/js/libs/draco/gltf/','https://unpkg.com/three@0.147.0/examples/js/libs/draco/gltf/']){
      const dracoLoader=new THREE.DRACOLoader();dracoLoader.setDecoderPath(path);
      try{if(typeof dracoLoader._initDecoder==='function')await dracoLoader._initDecoder();loader.setDRACOLoader(dracoLoader);window.suisuiDracoDecoderPath=path;dracoReady=true;break;}
      catch(error){decoderError=error;console.warn('Draco decoder source failed:',path,error);try{dracoLoader.dispose();}catch(_){}}
     }
     if(!dracoReady)throw new Error('Draco decoder could not load from either CDN: '+(decoderError?.message||decoderError));
    }
   }catch(dracoError){throw new Error('Draco decoder unavailable: '+(dracoError?.message||dracoError));}
   $('duckModelStatus').textContent=dracoReady?'Model loader ready':'Model loader ready; some models may need Draco support';
   $('shardModelStatus').textContent=dracoReady?'Model loader ready':'Model loader ready';
  }catch(e){
   console.error('GLTFLoader initialization failed: ',e);
   $('duckModelStatus').textContent='Model loader unavailable. Check connection and reload.';
   $('shardModelStatus').textContent='Model loader unavailable. Check connection and reload.';
   throw e;
  }
  if(loader){await loadBundledDuckTemplate();await loadBundledPorcelainTemplates();await loadLevel1CustomTools();}
  window.dispatchEvent(new Event('suisui-museum-engine-ready'));
  // Load the dedicated Level 3 guide before gameplay starts. If this fails, Level 3
  // will show a clear error instead of substituting any procedural/default duck.
  if(!window.suisuiMobile&&typeof window.loadLevel3CustomGuideModel==='function'){
   try{await window.loadLevel3CustomGuideModel();window.level3CustomGuideLoadError=null;}
   catch(level3GuideLoadError){window.level3CustomGuideLoadError=level3GuideLoadError;console.error('The supplied Level 3 guide GLB could not be loaded; no default guide will be shown.',level3GuideLoadError);}
  }
  init();
  window.dispatchEvent(new Event('suisui-museum-engine-ready'));
  // Compile scene materials while the loading curtain is still visible, then paint one complete frame.
  // This avoids the multi-frame shader-compilation stutter/flash on first opening.
  try{renderer.compile(scene,camera);renderer.render(scene,camera)}catch(prewarmError){console.warn('Shader prewarm was skipped; the scene will compile on demand:',prewarmError)}
  $('loadError').classList.remove('show');$('engineStatus').textContent='';$('engineStatus').style.display='none';animate();initializeAdventureFlow();
 }catch(e){console.error(e);$('engineStatus').textContent='3D scene or bundled porcelain models failed to load';$('loadError').classList.add('show');$('loadError').innerHTML='The 3D scene or one of the five bundled porcelain models could not be loaded.<br><small>'+String(e?.message||e)+'</small><br>Check your internet connection and GLB/Draco decoder CDN access, then refresh.<br><button id="retryBtn" class="btn primary" style="margin-top:12px">Retry Loading</button>'; $('retryBtn').addEventListener('click',()=>location.reload());
  const splash=$('adventureBootSplash');
  if(splash){splash.innerHTML='<div class="adventureBootPanel"><div class="adventureBootMark">!</div><div class="adventureBootTitle">ADVENTURE MAP</div><div class="adventureBootText">The 3D worlds could not load</div><div class="adventureBootSub">Check your internet connection, then try again.</div><button id="adventureBootRetry" class="btn primary" type="button">Retry Loading</button></div>';const retry=$('adventureBootRetry');if(retry)retry.addEventListener('click',()=>location.reload());const details=splash.querySelector('.adventureBootSub');if(details){details.textContent=String(e?.message||e);details.style.overflowWrap='anywhere';details.style.maxHeight='35vh';details.style.overflow='auto';}}
 }
}
function makeFineBumpTexture(){
 const c=document.createElement('canvas');c.width=c.height=512;const g=c.getContext('2d');
 const img=g.createImageData(512,512);
 for(let y=0;y<512;y++)for(let x=0;x<512;x++){
  const i=(y*512+x)*4;const grain=(Math.random()-.5)*48;const wave=Math.sin(x*.19+Math.sin(y*.07)*2)*3+Math.sin(y*.23)*2;const v=Math.max(0,Math.min(255,128+grain+wave));img.data[i]=img.data[i+1]=img.data[i+2]=v;img.data[i+3]=255;
 }
 g.putImageData(img,0,0);
 // Fine, irregular pores give soil, wood, fabric and ceramic a tactile surface without adding geometry.
 for(let i=0;i<1800;i++){const x=Math.random()*512,y=Math.random()*512,r=Math.random()*1.15+.2;g.globalAlpha=.08+Math.random()*.16;g.fillStyle=Math.random()>.5?'#ffffff':'#000000';g.beginPath();g.ellipse(x,y,r,r*(.45+Math.random()),Math.random()*Math.PI,0,Math.PI*2);g.fill()}g.globalAlpha=1;
 const t=new THREE.CanvasTexture(c);t.wrapS=t.wrapT=THREE.RepeatWrapping;t.repeat.set(2,2);t.generateMipmaps=true;t.minFilter=THREE.LinearMipmapLinearFilter;t.magFilter=THREE.LinearFilter;t.anisotropy=Math.min(12,renderer.capabilities.getMaxAnisotropy());return t;
}
function applyFineMaterialDetail(){
 const bump=makeFineBumpTexture();
 scene.traverse(o=>{
  if(!o.isMesh||!o.material||o.userData.smoothPorcelain)return;
  const mats=Array.isArray(o.material)?o.material:[o.material];
  for(const m of mats){
   if(!m.isMeshStandardMaterial&&!m.isMeshPhysicalMaterial)continue;
   if(!m.bumpMap){m.bumpMap=bump;m.bumpScale=(m.roughness??.7)<.38?.012:(m.roughness??.7)>.8?.035:.022;m.needsUpdate=true;}
   if(m.map){m.map.anisotropy=Math.min(12,renderer.capabilities.getMaxAnisotropy());}
  }
 });
}
function makeNoiseTexture(base,colors){const c=document.createElement('canvas');c.width=c.height=1024;const g=c.getContext('2d');g.fillStyle=base;g.fillRect(0,0,1024,1024);for(let i=0;i<14500;i++){g.globalAlpha=.08+Math.random()*.14;g.fillStyle=colors[i%colors.length];g.beginPath();g.ellipse(Math.random()*1024,Math.random()*1024,Math.random()*3.0+.35,Math.random()*1.8+.35,Math.random()*6.28,0,Math.PI*2);g.fill()}g.globalAlpha=1;const t=new THREE.CanvasTexture(c);t.wrapS=t.wrapT=THREE.RepeatWrapping;t.repeat.set(3,2);t.generateMipmaps=true;t.minFilter=THREE.LinearMipmapLinearFilter;t.magFilter=THREE.LinearFilter;return t}
// v4.7: physically legible surface maps for the field equipment (procedural, offline, no external assets).
function makeWoodGrainTexture(){
 const c=document.createElement('canvas');c.width=1024;c.height=512;const g=c.getContext('2d');
 g.fillStyle='#846344';g.fillRect(0,0,c.width,c.height);
 for(let i=0;i<95;i++){const y=Math.random()*512,amp=1+Math.random()*5,phase=Math.random()*6.28,period=90+Math.random()*260;g.beginPath();g.moveTo(0,y);for(let x=0;x<=1024;x+=8)g.lineTo(x,y+Math.sin(x/period+phase)*amp+Math.sin(x/(period*.29)+phase)*amp*.22);g.strokeStyle=['#5b4028','#a08055','#6c4c30','#b08d5e'][i%4];g.globalAlpha=.12+Math.random()*.18;g.lineWidth=.4+Math.random()*2;g.stroke();}
 for(let i=0;i<180;i++){const x=Math.random()*1024,y=Math.random()*512;g.globalAlpha=.12;g.fillStyle='#35261a';g.beginPath();g.ellipse(x,y,1+Math.random()*4,.4+Math.random()*1.3,Math.random()*.2,0,Math.PI*2);g.fill()}g.globalAlpha=1;
 const t=new THREE.CanvasTexture(c);t.wrapS=t.wrapT=THREE.RepeatWrapping;t.repeat.set(1.6,1);t.anisotropy=Math.min(12,renderer.capabilities.getMaxAnisotropy());t.generateMipmaps=true;t.minFilter=THREE.LinearMipmapLinearFilter;return t;
}
function makeWovenTexture(){
 const c=document.createElement('canvas');c.width=c.height=512;const g=c.getContext('2d');g.fillStyle='#77765b';g.fillRect(0,0,512,512);
 for(let i=0;i<512;i+=4){g.strokeStyle=i%8?'#b4aa83':'#393e30';g.globalAlpha=.12;g.lineWidth=1;g.beginPath();g.moveTo(i,0);g.lineTo(i,512);g.stroke();g.beginPath();g.moveTo(0,i);g.lineTo(512,i);g.stroke();}g.globalAlpha=1;
 for(let i=0;i<1100;i++){g.globalAlpha=.06+Math.random()*.10;g.fillStyle=Math.random()>.5?'#e1d2a8':'#262b21';g.fillRect(Math.random()*512,Math.random()*512,1+Math.random()*3,1)}g.globalAlpha=1;
 const t=new THREE.CanvasTexture(c);t.wrapS=t.wrapT=THREE.RepeatWrapping;t.repeat.set(2,2);t.anisotropy=Math.min(12,renderer.capabilities.getMaxAnisotropy());return t;
}
function makeScratchedMetalTexture(){
 const c=document.createElement('canvas');c.width=512;c.height=512;const g=c.getContext('2d');g.fillStyle='#8c8d83';g.fillRect(0,0,512,512);
 for(let i=0;i<2400;i++){const x=Math.random()*512,y=Math.random()*512;g.globalAlpha=.04+Math.random()*.16;g.strokeStyle=Math.random()>.5?'#f4eee0':'#272923';g.lineWidth=.3+Math.random()*.8;g.beginPath();g.moveTo(x,y);g.lineTo(x+Math.random()*24,y+(Math.random()-.5)*1.5);g.stroke()}g.globalAlpha=1;
 const t=new THREE.CanvasTexture(c);t.wrapS=t.wrapT=THREE.RepeatWrapping;t.repeat.set(1,1);t.anisotropy=Math.min(12,renderer.capabilities.getMaxAnisotropy());return t;
}
function addSurfaceMaps(material,texture,scale){material.map=texture;material.bumpMap=texture;material.bumpScale=scale;material.needsUpdate=true;}

window.addEventListener('pageshow',event=>{
 if(event.persisted){
  // A bfcache restore is effectively reopening the game; reload through the
  // standard startup reset path so no level or collection progress survives.
  window.location.reload();
 }
});
function init(){
 // Render the Level 2 finish dialog as a direct child of body. The Level 2 HUD
 // has its own stacking context (z-index:40), while the frozen bedroom cutscene
 // sits above it (z-index:69). Keeping the dialog inside that HUD hid it behind
 // the cutscene canvas even when the .show class was applied.
 const finishOverlay=$('ritualFinishBack');
 if(finishOverlay&&finishOverlay.parentElement!==document.body)document.body.appendChild(finishOverlay);
 scene=new THREE.Scene();scene.background=new THREE.Color('#353127');scene.fog=new THREE.Fog('#353127',34,82);
 camera=new THREE.PerspectiveCamera(45,1,.1,120);camera.position.set(0,9.7,10.8);camera.up.set(0,1,0);camera.lookAt(0,-.38,0);
 renderer=new THREE.WebGLRenderer({canvas,antialias:!window.suisuiMobile,alpha:false,powerPreference:'high-performance',stencil:false,preserveDrawingBuffer:false});
 // Performance-friendly render scale: avoid forcing 1.5x pixel density on phones and modest GPUs.
 renderQualityProfile=getRenderQualityProfile(renderer);renderer.setPixelRatio(renderQualityProfile.currentDpr);renderer.shadowMap.enabled=true;renderer.shadowMap.type=THREE.PCFSoftShadowMap;renderer.shadowMap.autoUpdate=true;renderer.outputEncoding=THREE.sRGBEncoding;renderer.toneMapping=THREE.ACESFilmicToneMapping;renderer.toneMappingExposure=1.02;
 renderer.sortObjects=true;
 const studioEnvironment=createSoftStudioEnvironment(renderer);if(studioEnvironment)scene.environment=studioEnvironment;
 // Soft natural daylight: a warm key light, neutral sky fill and restrained ground bounce.
 scene.add(new THREE.HemisphereLight(0xe5e8e4,0x302318,1.0));
 const sun=new THREE.DirectionalLight(0xffe0bc,1.58);sun.position.set(-5,12,7);sun.castShadow=true;
 sun.shadow.mapSize.set(renderQualityProfile?.shadowResolution||1024,renderQualityProfile?.shadowResolution||1024);
 sun.shadow.camera.left=-19;sun.shadow.camera.right=19;sun.shadow.camera.top=22;sun.shadow.camera.bottom=-30;sun.shadow.camera.near=.5;sun.shadow.camera.far=78;sun.shadow.camera.updateProjectionMatrix();
 sun.shadow.bias=-.00016;sun.shadow.normalBias=.022;sun.shadow.radius=3;scene.add(sun);
 const fill=new THREE.DirectionalLight(0xdce5eb,.42);fill.position.set(8,5,-8);scene.add(fill);
 const bounce=new THREE.DirectionalLight(0xb88961,.20);bounce.position.set(-2,3,9);scene.add(bounce);
 shardMatrixDummy=new THREE.Object3D();dustGeometry=new THREE.DodecahedronGeometry(1,1);patchGeometry=new THREE.CircleGeometry(1,24);
 raycaster=new THREE.Raycaster();groundPlane=new THREE.Plane(new THREE.Vector3(0,1,0),-SURFACE_Y);pointerNdc=new THREE.Vector2();pointerHitPoint=new THREE.Vector3();
  // Continuous earth field: the ground plane extends far beyond the camera view, so no pit wall, rim or box edge is visible.
  const floorTex=makeNoiseTexture('#302219',['#493321','#211711','#593d27']);floorTex.repeat.set(34,30);floorTex.anisotropy=Math.min(12,renderer.capabilities.getMaxAnisotropy());
  const floorMat=new THREE.MeshStandardMaterial({map:floorTex,bumpMap:floorTex,bumpScale:.045,roughness:1,color:'#a08768'});
  const floor=new THREE.Mesh(new THREE.PlaneGeometry(180,180),floorMat);floor.rotation.x=-Math.PI/2;floor.position.y=PIT_BOTTOM_Y-.15;floor.receiveShadow=true;scene.add(floor);
 // Clearly marked playable rectangle. Tool movement is clamped to this inner frame.
 const boundaryMat=new THREE.MeshBasicMaterial({color:'#b28a56',transparent:true,opacity:.19,depthTest:false});const bx=HALF_W-.43,bz=HALF_D-.43,by=.245;for(const [x,z,sx,sz] of [[0,-bz,W-.86,.025],[0,bz,W-.86,.025],[-bx,0,.025,D-.86],[bx,0,.025,D-.86]]){const line=new THREE.Mesh(new THREE.BoxGeometry(sx,.012,sz),boundaryMat);line.position.set(x,by,z);line.renderOrder=5;scene.add(line)}
 makeSoil();chooseDuckBurialLocation(false);makeShards();makeDuck();makeTool();makeArchaeologyEnvironment();makePorcelainArtifacts();makeDistantArchaeologyBackdrop();applyFineMaterialDetail();optimizeSceneMaterials(scene);applySceneShadowQuality(scene);
 setLevel1MarkerPresentation();window.addEventListener('resize',resize);canvas.addEventListener('pointerdown',pointerDown);canvas.addEventListener('pointermove',pointerMove);window.addEventListener('pointerup',pointerUp);window.addEventListener('pointercancel',pointerUp);canvas.addEventListener('lostpointercapture',pointerUp);canvas.addEventListener('pointerleave',()=>{if(!dragging&&!cameraRunning){tool.visible=false;brushRing.visible=false}});$('cameraBtn').addEventListener('click',()=>cameraRunning?stopCamera():startCamera());$('downloadMarkersBtn').addEventListener('click',downloadMarkers);bindLevel1InputModeUI();$('closeModalBtn').addEventListener('click',()=>$('discoveryModal').classList.remove('show'));$('duckViewerNextLevel').addEventListener('click',completeLevel1AndReturnToSelection);
 $('ritualPrimaryBtn').addEventListener('click',ritualPrimaryAction);
 $('ritualHandBtn').addEventListener('click',()=>ritualHandEnabled?stopRitualHandControl():startRitualHandControl());
 initLevel2ModeButtons();
 $('ritualReplayFinish').addEventListener('click',()=>{ window.closeSuisuiBedCutscene?.();$('ritualFinishBack').classList.remove('show');resetRitual() });
 $('ritualReturnFinish').addEventListener('click',openLevelSelect);
 
 document.querySelectorAll('[data-level-select]').forEach(card=>{const level=Number(card.dataset.levelSelect);card.addEventListener('click',()=>chooseTutorialLevel(level));card.addEventListener('keydown',event=>{if(event.key==='Enter'||event.key===' '){event.preventDefault();chooseTutorialLevel(level);}})});
 $('cleanCameraBtn').addEventListener('click',()=>cameraRunning?stopCamera():startCamera());
 $('ritualHandCanvas').width=640;$('ritualHandCanvas').height=480;ritualHandCtx=$('ritualHandCanvas').getContext('2d');

 if(window.AR&&window.CV)registerDictionary();resize();updateProgress(true);
}
// Keep one immutable reference viewport for the lifetime of the page.
// Browser F11 can be toggled repeatedly; do not toggle/reset this reference
// on key presses, because each transition fires resize at a different height.
let stableViewReference=null;
let renderQualityProfile=null,renderQualitySampleStart=0,renderQualitySampleFrames=0,renderQualitySampleMs=0,renderQualityLastAdjust=0;
function getRenderQualityProfile(targetRenderer){
 const cores=navigator.hardwareConcurrency||4,memory=navigator.deviceMemory||4;
 const mobile=matchMedia('(pointer:coarse)').matches||/Android|iPhone|iPad|Mobile/i.test(navigator.userAgent||'');
 const maxTexture=targetRenderer?.capabilities?.maxTextureSize||4096;
 const lowPower=mobile||cores<=4||memory<=4||maxTexture<8192;
 const cap=mobile?1.1:(cores>=8&&memory>=8&&maxTexture>=8192?2:1.75);
 const deviceDpr=Math.max(.85,window.devicePixelRatio||1),maxDpr=Math.min(deviceDpr,cap);
 return {mobile,lowPower,maxDpr,minDpr:Math.min(maxDpr,lowPower ? 0.9 : 1),currentDpr:maxDpr,shadowResolution:mobile?512:(!lowPower&&cores>=8&&memory>=8&&maxTexture>=8192)?2048:1024,maxAnisotropy:Math.min(16,targetRenderer?.capabilities?.getMaxAnisotropy?.()||1)};
}
function createSoftStudioEnvironment(targetRenderer){
 if(!THREE.PMREMGenerator||!targetRenderer)return null;
 let tex=null,pmrem=null;
 try{
  const canvas=document.createElement('canvas');canvas.width=1024;canvas.height=512;
  const g=canvas.getContext('2d');
  const sky=g.createLinearGradient(0,0,0,512);sky.addColorStop(0,'#9da9ab');sky.addColorStop(.26,'#b9b6a8');sky.addColorStop(.52,'#817b70');sky.addColorStop(.76,'#51483e');sky.addColorStop(1,'#292724');g.fillStyle=sky;g.fillRect(0,0,1024,512);
  // Large, feathered highlights emulate soft paper windows and warm studio bounce.
  for(const spec of [{x:185,w:94,a:.18,c:'#fff0d4'},{x:500,w:132,a:.14,c:'#e7eee8'},{x:825,w:88,a:.16,c:'#ffe4bb'}]){
   const grad=g.createLinearGradient(spec.x-spec.w,0,spec.x+spec.w,0);grad.addColorStop(0,'rgba(255,255,255,0)');grad.addColorStop(.5,spec.c);grad.addColorStop(1,'rgba(255,255,255,0)');
   g.globalAlpha=spec.a;g.fillStyle=grad;g.fillRect(spec.x-spec.w,70,spec.w*2,300);
  }
  g.globalAlpha=1;
  tex=new THREE.CanvasTexture(canvas);tex.mapping=THREE.EquirectangularReflectionMapping;tex.encoding=THREE.sRGBEncoding;tex.needsUpdate=true;
  pmrem=new THREE.PMREMGenerator(targetRenderer);pmrem.compileEquirectangularShader();
  const env=pmrem.fromEquirectangular(tex).texture;tex.dispose();pmrem.dispose();return env;
 }catch(error){
  if(tex)tex.dispose();if(pmrem)pmrem.dispose();console.warn('Soft environment reflections unavailable; continuing with direct lighting.',error);return null;
 }
}
function optimizeSceneMaterials(root){
 if(!root||!renderer)return;
 const maxAniso=renderQualityProfile?.maxAnisotropy||Math.min(12,renderer.capabilities.getMaxAnisotropy());
 root.traverse(o=>{
  if(!o.isMesh||!o.material)return;
  const mats=Array.isArray(o.material)?o.material:[o.material];
  for(const m of mats){
   if(!m)continue;
   const dataMaps=new Set([m.bumpMap,m.normalMap,m.roughnessMap,m.metalnessMap,m.aoMap,m.displacementMap,m.alphaMap].filter(Boolean));
   const allMaps=['map','emissiveMap','roughnessMap','metalnessMap','normalMap','bumpMap','aoMap','alphaMap','displacementMap','envMap'];
   for(const key of allMaps){
    const tex=m[key];if(!tex||!tex.isTexture)continue;
    tex.anisotropy=Math.min(maxAniso,renderer.capabilities.getMaxAnisotropy());
    // Only color-only maps are sRGB; shared bump/roughness maps stay in linear data space.
    if((key==='map'||key==='emissiveMap')&&!dataMaps.has(tex)&&tex.encoding!==THREE.sRGBEncoding){tex.encoding=THREE.sRGBEncoding;tex.needsUpdate=true;}
   }
   if(m.isMeshStandardMaterial||m.isMeshPhysicalMaterial){
    if(Number.isFinite(m.roughness))m.roughness=THREE.MathUtils.clamp(m.roughness,.16,1);
    if(Number.isFinite(m.metalness))m.metalness=THREE.MathUtils.clamp(m.metalness,0,1);
   }
  }
 });
}
function applySceneShadowQuality(root){
 if(!root)return;
 const resolution=renderQualityProfile?.shadowResolution||1024;
 root.traverse(o=>{
  if(!o.isLight||!o.castShadow||!o.shadow)return;
  o.shadow.mapSize.set(resolution,resolution);
  o.shadow.radius=THREE.MathUtils.clamp(o.shadow.radius||2,2,4);
  if(o.shadow.camera)o.shadow.camera.updateProjectionMatrix();
 });
}
function updateAdaptiveRenderQuality(now,dt){
 if(!renderer||!renderQualityProfile)return;
 renderQualitySampleMs+=dt*1000;renderQualitySampleFrames++;
 if(!renderQualitySampleStart)renderQualitySampleStart=now;
 if(now-renderQualitySampleStart<2600)return;
 const average=renderQualitySampleMs/Math.max(1,renderQualitySampleFrames);
 let next=renderQualityProfile.currentDpr;
 if(average>25&&next>renderQualityProfile.minDpr+.02)next=Math.max(renderQualityProfile.minDpr,next-.15);
 else if(average<18&&next<renderQualityProfile.maxDpr-.02)next=Math.min(renderQualityProfile.maxDpr,next+.10);
 if(Math.abs(next-renderQualityProfile.currentDpr)>=.04&&now-renderQualityLastAdjust>4500){
  renderQualityProfile.currentDpr=next;renderer.setPixelRatio(next);
  const w=Math.max(1,viewport.clientWidth),h=Math.max(1,viewport.clientHeight);renderer.setSize(w,h,false);renderQualityLastAdjust=now;
 }
 renderQualitySampleStart=now;renderQualitySampleFrames=0;renderQualitySampleMs=0;
}
function resize(){
 if(!renderer||!camera||!viewport)return;
 const w=Math.max(1,viewport.clientWidth),h=Math.max(1,viewport.clientHeight);
 if(!stableViewReference){
  stableViewReference={height:h,fov:camera.fov||45};
 }
 renderer.setSize(w,h,false);
 camera.aspect=w/h;
 // Keep one stable camera field of view through F11 and browser-resize events.
 // Only the canvas aspect ratio changes, so the scene does not unexpectedly zoom
 // or expand over the fixed HUD panels when the browser chrome disappears.
 const baseFov=stableViewReference.fov;
 // Keep the full horizontal play area visible on narrow windows. On wider
 // screens the vertical framing stays stable and the scene simply reveals more.
 const referenceAspect=16/10;
 const aspect=Math.max(window.suisuiMobile?.35:.72,camera.aspect);
 camera.fov=aspect<referenceAspect
  ? Math.min(window.suisuiMobile?115:78,2*Math.atan(Math.tan(THREE.MathUtils.degToRad(baseFov)*.5)*(referenceAspect/aspect))*180/Math.PI)
  : baseFov;
 camera.updateProjectionMatrix();
 if(duckCleaningMode)positionDuckCleaningHUD();
}
function writeSoilInstance(c,visible,markDirty=true){
 if(!c.instanced||!soilDummy)return;
 if(visible){soilDummy.position.copy(c.home);soilDummy.rotation.copy(c.homeRot);soilDummy.scale.copy(c.homeScale)}
 else{soilDummy.position.set(0,-1000,0);soilDummy.rotation.set(0,0,0);soilDummy.scale.set(0,0,0)}
 soilDummy.updateMatrix();c.instanced.setMatrixAt(c.instanceId,soilDummy.matrix);c.visible=visible;if(markDirty)dirtySoilBatches.add(c.instanced);
}
function flushRenderBatches(){for(const b of dirtySoilBatches)b.instanceMatrix.needsUpdate=true;dirtySoilBatches.clear();for(const b of dirtyShardBatches)b.instanceMatrix.needsUpdate=true;dirtyShardBatches.clear();if(terrainDirty&&terrainTiles){terrainTiles.instanceMatrix.needsUpdate=true;if(terrainTiles.instanceColor)terrainTiles.instanceColor.needsUpdate=true;terrainDirty=false}}
function writeTerrainColumn(column,markDirty=true){
 if(!terrainTiles||!terrainDummy||column.terrainId==null)return;
 const bottomY=PIT_BOTTOM_Y-.08;
 const topY=SURFACE_Y-column.depth*SOIL_LAYER_STEP-.035;
 const h=Math.max(.08,topY-bottomY);
 terrainDummy.position.set(column.x,(topY+bottomY)*.5,column.z);
 terrainDummy.rotation.set(0,0,0);terrainDummy.scale.set(1,h,1);terrainDummy.updateMatrix();
 terrainTiles.setMatrixAt(column.terrainId,terrainDummy.matrix);
 if(!column.terrainColors){const palette=['#6b4930','#5a3d28','#4b3322','#3c291c','#302117','#251a13'];column.terrainColors=palette.map(hex=>new THREE.Color(hex).multiplyScalar(column.terrainShade||1));}
 if(terrainTiles.setColorAt)terrainTiles.setColorAt(column.terrainId,column.terrainColors[Math.min(column.depth,column.terrainColors.length-1)]);
 if(markDirty){terrainDirty=true;terrainRevision++;dirtyTerrainColumns.add(column);}
}
function getSoilDebrisMaterial(color){if(!soilDynamicMaterials.has(color))soilDynamicMaterials.set(color,new THREE.MeshStandardMaterial({color,roughness:1,flatShading:false}));return soilDynamicMaterials.get(color)}
function getColumnAt(x,z){if(!soilGrid.length)return null;const ix=Math.round((x-soilStartX)/SOIL_SPACING),iz=Math.round((z-soilStartZ)/SOIL_SPACING);if(ix<0||iz<0||ix>=soilNX||iz>=soilNZ)return null;return soilGrid[ix]?.[iz]||null}
function getDepthAt(x,z){const c=getColumnAt(x,z);return c&&c.interactive?c.depth:0}
function getShardHalfHeight(s){return Number.isFinite(s.customHalfHeight)?s.customHalfHeight:.0275*(s.scale||1)}
function getShardRestY(s,x=s.mesh.position.x,z=s.mesh.position.z){
 const col=getColumnAt(x,z),depth=col&&col.interactive?col.depth:(s.column?.depth||0);
 const localGroundTop=SURFACE_Y-depth*SOIL_LAYER_STEP-.035;
 return Math.max(PIT_BOTTOM_Y+.025,localGroundTop+getShardHalfHeight(s));
}
function toolHeightAt(x,z){return SURFACE_Y+.27-getDepthAt(x,z)*SOIL_LAYER_STEP;}
// v4.9: subdivided, subtly displaced geometry gives soil clods and rocks rounded, non-repeating silhouettes.
// v5.0: eight earth-clod silhouettes with restrained, geological variation.
// Each geometry is shared by instancing, so richer shapes do not create one mesh per clod.
function makeHighDetailClod(radius,seed=0,variant=0){
 const detail=[2,1,2,2,2,1,2,1][variant%8];
 const geo=new THREE.IcosahedronGeometry(radius,detail),pos=geo.attributes.position;
 const amplitudes=[.075,.13,.065,.075,.082,.145,.105,.12];
 const formScale=[
  [1.00,.96,1.00], // softly rounded clod
  [1.04,.86,.94],  // angular, broken clod
  [.98,.66,1.08],  // flattened, layered piece
  [1.12,.82,.88],  // broad and short
  [.88,.87,1.12],  // elongated side-on
  [1.05,.72,1.00], // jagged compact chunk
  [1.03,1.02,.96], // high, irregular lump
  [1.10,.62,1.06]  // thin slab-like clod
 ][variant%8];
 const amp=amplitudes[variant%8];
 for(let i=0;i<pos.count;i++){
  const x=pos.getX(i),y=pos.getY(i),z=pos.getZ(i),len=Math.max(1e-6,Math.hypot(x,y,z));
  const nx=x/len,ny=y/len,nz=z/len;
  const noise=Math.sin(nx*(5.7+variant*.63)+seed*1.7)*Math.sin(ny*(5.1+variant*.31)-seed*.8)*.42
    +Math.sin(nz*(7.2+variant*.47)+nx*3.2+seed)*.34+Math.cos(ny*(8.4+variant*.39)+nz*2.4-seed*.4)*.24;
  let radial=len*(1+amp*noise);
  // Some clods have a naturally compressed underside or an off-centre shoulder;
  // avoiding a repeated perfect sphere is more important than making every clod spiky.
  if(variant===5 && ny<-.18) radial*=1+Math.max(-.10,ny*.12);
  if(variant===7) radial*=1+.035*Math.sin(nx*4.1+nz*3.3+seed);
  let px=nx*radial*formScale[0],py=ny*radial*formScale[1],pz=nz*radial*formScale[2];
  if(variant===3) px+=radius*.08*(ny+.2);
  if(variant===4) pz+=radius*.07*(ny-.1);
  pos.setXYZ(i,px,py,pz);
 }
 geo.computeVertexNormals();geo.computeBoundingSphere();return geo;
}
function makeNaturalRockGeometry(detail=2,amplitude=.055,seed=0){
 const geo=new THREE.IcosahedronGeometry(1,detail),pos=geo.attributes.position;
 for(let i=0;i<pos.count;i++){
  const x=pos.getX(i),y=pos.getY(i),z=pos.getZ(i),len=Math.max(1e-6,Math.hypot(x,y,z));
  const nx=x/len,ny=y/len,nz=z/len;
  const n=Math.sin(nx*5.3+ny*2.9+seed)*.42+Math.sin(nz*7.7-nx*2.2+seed*.7)*.33+Math.cos(ny*8.1+nz*4.4+seed*1.3)*.25;
  const r=len*(1+amplitude*n);pos.setXYZ(i,nx*r,ny*r,nz*r);
 }
 geo.computeVertexNormals();geo.computeBoundingSphere();return geo;
}
function makeNaturalHillGeometry(){
 const geo=new THREE.SphereGeometry(1,56,40),pos=geo.attributes.position;
 for(let i=0;i<pos.count;i++){
  const x=pos.getX(i),y=pos.getY(i),z=pos.getZ(i),len=Math.max(1e-6,Math.hypot(x,y,z));
  const nx=x/len,ny=y/len,nz=z/len;
  const n=Math.sin(nx*5.4+nz*2.2)*.52+Math.sin(nz*7.1+ny*2.6)*.28+Math.cos(nx*3.3-ny*5.8)*.20;
  const r=len*(1+.035*n);pos.setXYZ(i,nx*r,ny*r,nz*r);
 }
 geo.computeVertexNormals();geo.computeBoundingSphere();return geo;
}
function makeSoil(){
 soilGeos=Array.from({length:8},(_,i)=>makeHighDetailClod([.232,.226,.238,.235,.230,.242,.236,.228][i],i,[0,1,2,3,4,5,6,7][i]));soilDummy=new THREE.Object3D();terrainDummy=new THREE.Object3D();soilInstances=[];
 const spacing=SOIL_SPACING;soilNX=Math.ceil((W+4.0)/spacing);if(soilNX%2===0)soilNX++;soilNZ=Math.ceil((D+4.0)/spacing);if(soilNZ%2===0)soilNZ++;
 soilStartX=-((soilNX-1)*spacing)/2;soilStartZ=-((soilNZ-1)*spacing)/2;soilGrid=Array.from({length:soilNX},()=>Array(soilNZ).fill(null));
 // Muted earth-only palette: warm umber, ochre-brown and a little grey-brown; no saturated or rainbow colours.
 const palette=[
  ['#493527','#513b2a','#5a422e','#443124','#604832','#4d3828','#57412f','#3e2c20'],
  ['#402d20','#493323','#503a2a','#3b2a1f','#57402d','#453124','#4b3728','#36261c'],
  ['#38281d','#412e21','#493426','#34251b','#503b2c','#3d2b20','#443226','#302219'],
  ['#32241a','#3b291e','#422f22','#2e2118','#493526','#36271d','#3e2c21','#2a1e16'],
  ['#2c1f17','#33241a','#3a291d','#281c15','#412e20','#302118','#37261c','#251a14']
 ];
 const shapeProfiles=[
  [1.00,.92,1.00],[1.08,.84,.94],[.97,.68,1.12],[1.12,.78,.88],
  [.88,.82,1.13],[1.06,.70,1.00],[1.02,1.00,.94],[1.10,.64,1.05]
 ];
 const groups=Array.from({length:SOIL_LAYER_COUNT},()=>Array.from({length:soilGeos.length},()=>[]));soil.length=0;soilColumns.length=0;
 for(let ix=0;ix<soilNX;ix++){
  soilGrid[ix]=Array(soilNZ).fill(null);
  for(let iz=0;iz<soilNZ;iz++){
   const x=soilStartX+ix*spacing,z=soilStartZ+iz*spacing;
   const interactive=Math.abs(x)<=HALF_W-.02&&Math.abs(z)<=HALF_D-.02;
   const column={ix,iz,x,z,interactive,depth:0,lastDugAt:0,layers:[],surfaceShardPlanned:false,surfaceShard:null,terrainId:null,terrainShade:.92+Math.random()*.16,terrainColors:null,shards:[],siteOverlay:false};soilGrid[ix][iz]=column;soilColumns.push(column);
   for(let layer=0;layer<SOIL_LAYER_COUNT;layer++){
    const shape=Math.floor(Math.random()*soilGeos.length),profile=shapeProfiles[shape],homeX=x+(layer===0?0:(Math.random()-.5)*.055),homeZ=z+(layer===0?0:(Math.random()-.5)*.055);
    const color=palette[layer][Math.floor(Math.random()*palette[layer].length)];
    const c={column,layer,shape,geometry:soilGeos[shape],color,home:new THREE.Vector3(homeX,SURFACE_Y-layer*SOIL_LAYER_STEP+(Math.random()-.5)*.012,homeZ),homeRot:new THREE.Euler((Math.random()-.5)*.28,Math.random()*Math.PI*2,(Math.random()-.5)*.28),homeScale:new THREE.Vector3(profile[0]*(.91+Math.random()*.18),profile[1]*(.92+Math.random()*.16),profile[2]*(.91+Math.random()*.18)),r:.235,removed:false,active:interactive&&layer===0,nearDuck:interactive&&Math.hypot(homeX-DUCK_X,homeZ-DUCK_Z)<1.25,instanced:null,instanceId:-1,visible:layer===0};
    column.layers.push(c);if(interactive||layer===0)groups[layer][shape].push(c);if(interactive)soil.push(c);
   }
  }
 }
 // Exactly half of the interactive cells begin with a ceramic shard instead of a visible soil clod.
 const surfaceCandidates=soilColumns.filter(c=>c.interactive);
 for(let i=surfaceCandidates.length-1;i>0;i--){const j=Math.floor(Math.random()*(i+1));[surfaceCandidates[i],surfaceCandidates[j]]=[surfaceCandidates[j],surfaceCandidates[i]]}
 for(let i=0;i<Math.floor(surfaceCandidates.length/2);i++){
  const col=surfaceCandidates[i];col.surfaceShardPlanned=true;const top=col.layers[0];top.active=false;top.visible=false;
 }
 // A solid, texture-tinted terrain column under every cell gives the dig a real vertical cut face.
 const terrainTex=makeNoiseTexture('#4a3221',['#62452e','#342316','#755234','#3c2819']);terrainTex.repeat.set(1.6,1.6);
 terrainTileGeo=new THREE.BoxGeometry(spacing*1.045,1,spacing*1.045);
 const terrainMat=new THREE.MeshStandardMaterial({map:terrainTex,color:'#ffffff',roughness:1,flatShading:true});
 terrainTiles=new THREE.InstancedMesh(terrainTileGeo,terrainMat,soilColumns.length);terrainTiles.castShadow=false;terrainTiles.receiveShadow=true;terrainTiles.frustumCulled=false;scene.add(terrainTiles);
 soilColumns.forEach((col,id)=>{col.terrainId=id;writeTerrainColumn(col,false)});terrainTiles.instanceMatrix.needsUpdate=true;if(terrainTiles.instanceColor)terrainTiles.instanceColor.needsUpdate=true;terrainDirty=false;
 for(let layer=0;layer<SOIL_LAYER_COUNT;layer++)for(let shape=0;shape<soilGeos.length;shape++){
  const list=groups[layer][shape];if(!list.length)continue;
  const mat=new THREE.MeshStandardMaterial({color:'#ffffff',roughness:.96,flatShading:false});
  const inst=new THREE.InstancedMesh(soilGeos[shape],mat,list.length);inst.castShadow=false;inst.receiveShadow=true;inst.frustumCulled=false;scene.add(inst);soilInstances.push(inst);
  list.forEach((c,id)=>{c.instanced=inst;c.instanceId=id;inst.setColorAt(id,new THREE.Color(c.color));writeSoilInstance(c,layer===0&&!c.column.surfaceShardPlanned)});
  inst.instanceMatrix.needsUpdate=true;if(inst.instanceColor)inst.instanceColor.needsUpdate=true;
 }
 dirtySoilBatches.clear();
}
function extrudedShard(points){
 const shape=new THREE.Shape();shape.moveTo(points[0][0],points[0][1]);for(let i=1;i<points.length;i++)shape.lineTo(points[i][0],points[i][1]);shape.closePath();
 const g=new THREE.ExtrudeGeometry(shape,{depth:.055,bevelEnabled:true,bevelSegments:4,curveSegments:12,steps:1,bevelSize:.012,bevelThickness:.008});g.translate(0,0,-.0275);g.rotateX(-Math.PI/2);g.computeVertexNormals();return g;
}
function shardGeo(){
 // Ordinary sherd: irregular broken pottery silhouette, no special mark.
 return extrudedShard([[-.30,-.17],[.10,-.22],[.28,-.07],[.22,.11],[.03,.20],[-.19,.14],[-.31,.02]]);
}
function specialShardGeo(){
 // Collectible sherd silhouette: broader, scalloped and recognisably different from ordinary fragments.
 return extrudedShard([[-.34,-.08],[-.29,-.22],[-.18,-.17],[-.12,-.27],[.00,-.20],[.13,-.27],[.21,-.15],[.33,-.12],[.28,.02],[.34,.13],[.19,.18],[.08,.14],[-.02,.25],[-.13,.17],[-.25,.21],[-.31,.08]]);
}
let specialMarkTexture=null,specialMarkMaterial=null;
function getSpecialMarkMaterial(){
 if(specialMarkMaterial)return specialMarkMaterial;
 // One crisp decal replaces multiple tiny meshes per collectible shard, reducing draw calls without removing the detail.
 const cv=document.createElement('canvas');cv.width=cv.height=384;const ctx=cv.getContext('2d');
 const cx=192,cy=192;ctx.clearRect(0,0,384,384);ctx.lineJoin='round';ctx.lineCap='round';
 ctx.beginPath();ctx.arc(cx,cy,174,0,Math.PI*2);ctx.fillStyle='#173f60';ctx.fill();
 ctx.beginPath();ctx.arc(cx,cy,181,0,Math.PI*2);ctx.strokeStyle='#d2aa63';ctx.lineWidth=13;ctx.stroke();
 ctx.beginPath();ctx.arc(cx,cy,135,0,Math.PI*2);ctx.strokeStyle='#8eb0bd';ctx.lineWidth=8;ctx.stroke();
 const petals=[[cx-61,cy],[cx+61,cy],[cx,cy-61],[cx,cy+61]];
 petals.forEach(([x,y],i)=>{ctx.beginPath();ctx.arc(x,y,37,0,Math.PI*2);ctx.fillStyle=i%2?'#f0dfb6':'#8eb0bd';ctx.fill()});
 ctx.beginPath();ctx.arc(cx,cy,34,0,Math.PI*2);ctx.fillStyle='#d2aa63';ctx.fill();
 specialMarkTexture=new THREE.CanvasTexture(cv);specialMarkTexture.needsUpdate=true;
 if('colorSpace' in specialMarkTexture&&THREE.SRGBColorSpace)specialMarkTexture.colorSpace=THREE.SRGBColorSpace;else if('encoding' in specialMarkTexture&&THREE.sRGBEncoding)specialMarkTexture.encoding=THREE.sRGBEncoding;
 specialMarkTexture.anisotropy=Math.min(4,renderer?.capabilities?.getMaxAnisotropy?.()||1);
 specialMarkMaterial=new THREE.MeshBasicMaterial({map:specialMarkTexture,transparent:true,alphaTest:.025,side:THREE.DoubleSide,depthWrite:false,toneMapped:false});
 return specialMarkMaterial;
}
function addSpecialMark(mesh,normalizedHeight=null){
 const isNormalized=Number.isFinite(normalizedHeight);
 const top=isNormalized ? Math.max(.035,normalizedHeight*.5+.006) : .034;
 const scale=isNormalized ? 1 : .98;
 const mark=new THREE.Mesh(new THREE.PlaneGeometry(.264*scale,.264*scale),getSpecialMarkMaterial());
 mark.rotation.x=-Math.PI/2;mark.position.set(0,top,0);mark.renderOrder=3;mesh.add(mark);mesh.userData.specialMark=mark;
}
function makeShards(){
 const geo=shardGeo(),specialGeo=specialShardGeo();
 const colors=['#887865','#737d78','#8d8270','#946f54','#999283','#71675b','#898174'];
 const materialCache=new Map();
 const getMat=color=>{if(!materialCache.has(color))materialCache.set(color,new THREE.MeshStandardMaterial({color,roughness:.46,metalness:.005,side:THREE.DoubleSide}));return materialCache.get(color)};
 const addShard=(column,depth,surface)=>{
  const color=colors[Math.floor(Math.random()*colors.length)],scale=.72+Math.random()*.62;
  const px=column.x+(Math.random()-.5)*(surface?.045:.10),pz=column.z+(Math.random()-.5)*(surface?.045:.10);
  const halfThickness=.0275*scale;const homeY=SURFACE_Y-depth*SOIL_LAYER_STEP-.035+halfThickness;
  const m=new THREE.Mesh(geo,getMat(color));m.position.set(px,homeY,pz);m.rotation.set((Math.random()-.5)*.10,(Math.random()-.5)*Math.PI*2,(Math.random()-.5)*.10);m.scale.set(scale,scale,scale);m.castShadow=true;m.receiveShadow=true;m.visible=surface;scene.add(m);
  const s={mesh:m,homeX:px,homeZ:pz,homeY,homeRot:m.rotation.y,homeRX:m.rotation.x,homeRZ:m.rotation.z,homeScale:m.scale.clone(),velocity:new THREE.Vector3(),angular:new THREE.Vector3(),radius:.19*scale+.07,floorY:homeY,covered:!surface,moved:false,collected:false,collecting:false,mass:.45+scale*.25,physicsActive:false,template:false,coverDepth:depth,variant:0,surface,column,scale,special:false,specialId:0,normalHintShown:false,geometryNormal:geo,geometrySpecial:specialGeo,materialNormal:m.material,color,batch:null,instanceId:-1,customHalfHeight:null};
  if(!column.shards)column.shards=[];column.shards.push(s);if(surface){column.surfaceShard=s;column.surfaceSoilRevealed=false;}
  shards.push(s);return s;
 };
 // Fill about half of the visible surface cells with ordinary ceramic sherds.
 const surfaceCols=soilColumns.filter(c=>c.interactive&&c.surfaceShardPlanned);
 surfaceCols.forEach(col=>addShard(col,0,true));
 // More ordinary shards are buried at multiple depths and appear as the soil is removed.
 const allInteractive=soilColumns.filter(c=>c.interactive);
 const buriedCount=Math.max(90,Math.floor(allInteractive.length*.09));
 for(let i=0;i<buriedCount;i++){
  const col=allInteractive[Math.floor(Math.random()*allInteractive.length)];
  const depth=1+Math.floor(Math.random()*(SOIL_LAYER_COUNT-1));
  addShard(col,depth,false);
 }
 // Broken pottery fragments remain as movable archaeological debris. The five
 // intact porcelain vessels are now the only collectible objects in Level 1.
 batchOrdinaryShards();
}
function syncShardInstance(s){
 if(!s.batch||s.instanceId<0||!shardMatrixDummy)return;
 const visible=!!s.mesh.visible&&!s.covered&&!s.collected;
 if(visible){shardMatrixDummy.position.copy(s.mesh.position);shardMatrixDummy.rotation.copy(s.mesh.rotation);shardMatrixDummy.scale.copy(s.mesh.scale)}
 else{shardMatrixDummy.position.set(0,-1000,0);shardMatrixDummy.rotation.set(0,0,0);shardMatrixDummy.scale.set(0,0,0)}
 shardMatrixDummy.updateMatrix();s.batch.setMatrixAt(s.instanceId,shardMatrixDummy.matrix);dirtyShardBatches.add(s.batch);
}
function batchOrdinaryShards(){
 const byColor=new Map();
 for(const s of shards){if(s.special)continue;const key=s.color;if(!byColor.has(key))byColor.set(key,[]);byColor.get(key).push(s)}
 for(const [color,list] of byColor){
  const material=list[0].materialNormal;const batch=new THREE.InstancedMesh(list[0].geometryNormal,material,list.length);batch.castShadow=true;batch.receiveShadow=true;batch.frustumCulled=false;if(batch.instanceMatrix.setUsage)batch.instanceMatrix.setUsage(THREE.DynamicDrawUsage);scene.add(batch);ordinaryShardBatches.push(batch);
  list.forEach((s,id)=>{const old=s.mesh;scene.remove(old);const holder=new THREE.Object3D();holder.position.copy(old.position);holder.rotation.copy(old.rotation);holder.scale.copy(old.scale);holder.visible=old.visible;s.mesh=holder;s.batch=batch;s.instanceId=id;syncShardInstance(s)});batch.instanceMatrix.needsUpdate=true;
 }
 dirtyShardBatches.clear();
}
function unbatchOrdinaryShards(){
 if(!ordinaryShardBatches.length)return;
 for(const batch of ordinaryShardBatches)scene.remove(batch);ordinaryShardBatches.length=0;dirtyShardBatches.clear();
 for(const s of shards){if(!s.batch)continue;const holder=s.mesh;const mesh=new THREE.Mesh(s.geometryNormal,s.materialNormal);mesh.position.copy(holder.position);mesh.rotation.copy(holder.rotation);mesh.scale.copy(holder.scale);mesh.visible=holder.visible&&!s.covered&&!s.collected;mesh.castShadow=true;mesh.receiveShadow=true;scene.add(mesh);s.mesh=mesh;s.batch=null;s.instanceId=-1;}
}
function createDuckGroup(){
 const g=new THREE.Group();
 const ceramic=new THREE.MeshPhysicalMaterial({color:'#e4c77d',roughness:.32,metalness:0,clearcoat:.26,clearcoatRoughness:.28});
 const light=new THREE.MeshPhysicalMaterial({color:'#f3e5c5',roughness:.29,metalness:0,clearcoat:.22,clearcoatRoughness:.26});
 const glaze=new THREE.MeshPhysicalMaterial({color:'#a5b9b7',roughness:.25,metalness:0,clearcoat:.38,clearcoatRoughness:.22});
 const beak=new THREE.MeshPhysicalMaterial({color:'#bf7b4c',roughness:.38,metalness:0,clearcoat:.12,clearcoatRoughness:.3});
 const eye=new THREE.MeshStandardMaterial({color:'#242d27',roughness:.2});
 const bodyGeo=new THREE.SphereGeometry(.54,64,48),bellyGeo=new THREE.SphereGeometry(.48,56,40),neckGeo=new THREE.CylinderGeometry(.19,.27,.56,48,4),headGeo=new THREE.SphereGeometry(.29,56,40),eyeGeo=new THREE.SphereGeometry(.045,24,20),eyeRingGeo=new THREE.TorusGeometry(.067,.018,16,48);
 let m=new THREE.Mesh(bodyGeo,ceramic);m.scale.set(1.05,.66,.82);m.position.set(0,.43,0);m.castShadow=true;m.receiveShadow=true;g.add(m);
 m=new THREE.Mesh(bellyGeo,glaze);m.scale.set(1,.22,.78);m.position.set(0,.17,0);m.castShadow=true;m.receiveShadow=true;g.add(m);
 m=new THREE.Mesh(neckGeo,light);m.position.set(-.08,.78,.02);m.rotation.z=-.1;m.castShadow=true;m.receiveShadow=true;g.add(m);
 m=new THREE.Mesh(headGeo,light);m.position.set(-.12,1.06,.03);m.castShadow=true;m.receiveShadow=true;g.add(m);
 // A softly flattened, rounded bill reads as glazed ceramic rather than a sharp low-poly cone.
 m=new THREE.Mesh(new THREE.SphereGeometry(.15,40,28),beak);m.scale.set(1.25,.46,.73);m.rotation.z=.05;m.position.set(.18,1.025,.04);m.castShadow=true;m.receiveShadow=true;g.add(m);
 for(const side of [-1,1]){
  const e=new THREE.Mesh(eyeGeo,eye);e.position.set(-.08,1.14,side*.245);e.castShadow=true;g.add(e);
  const ring=new THREE.Mesh(eyeRingGeo,glaze);ring.position.set(-.08,1.14,side*.25);ring.scale.set(1,1,.7);g.add(ring);
 }
 return g;
}
function chooseDuckBurialLocation(requireDifferent=true){
 // Pick an actual playable soil column so the dig-depth trigger and the displayed duck share the same cell.
 const candidates=soilColumns.filter(col=>col.interactive&&Math.abs(col.x)<=HALF_W-2.0&&Math.abs(col.z)<=HALF_D-1.15);
 let pool=candidates.filter(col=>!requireDifferent||Math.hypot(col.x-DUCK_X,col.z-DUCK_Z)>=2.0);
 if(!pool.length)pool=candidates.filter(col=>col.x!==DUCK_X||col.z!==DUCK_Z);
 if(!pool.length)pool=candidates;
 if(!pool.length)return;
 const pick=pool[Math.floor(Math.random()*pool.length)];
 DUCK_X=pick.x;DUCK_Z=pick.z;lastDuckBurialX=DUCK_X;lastDuckBurialZ=DUCK_Z;
 // Recalculate the local digging counter radius for every soil chunk after changing the burial spot.
 for(const col of soilColumns)for(const layer of col.layers){layer.nearDuck=!!col.interactive&&Math.hypot(layer.home.x-DUCK_X,layer.home.z-DUCK_Z)<1.25;}
}
function makeDiscoveryMarker(){
 const group=new THREE.Group();
 const ringMat=new THREE.MeshBasicMaterial({color:0xffcf70,transparent:true,opacity:.96,depthTest:false,depthWrite:false,toneMapped:false,side:THREE.DoubleSide});
 const ringMat2=new THREE.MeshBasicMaterial({color:0xffe5a0,transparent:true,opacity:.73,depthTest:false,depthWrite:false,toneMapped:false,side:THREE.DoubleSide});
 const ring=new THREE.Mesh(new THREE.TorusGeometry(.58,.038,16,80),ringMat);ring.rotation.x=Math.PI/2;ring.position.y=.10;ring.renderOrder=990;group.add(ring);
 const ring2=new THREE.Mesh(new THREE.TorusGeometry(.40,.018,12,64),ringMat2);ring2.rotation.x=Math.PI/2;ring2.position.y=.13;ring2.renderOrder=991;group.add(ring2);
 const beamMat=new THREE.MeshBasicMaterial({color:0xffc65e,transparent:true,opacity:.32,depthTest:false,depthWrite:false,toneMapped:false});
 const beam=new THREE.Mesh(new THREE.CylinderGeometry(.025,.075,1.32,24,1,true),beamMat);beam.position.y=.86;beam.renderOrder=989;group.add(beam);
 const arrow=new THREE.Mesh(new THREE.ConeGeometry(.15,.27,24,2),ringMat.clone());arrow.rotation.x=Math.PI;arrow.position.y=1.53;arrow.renderOrder=992;group.add(arrow);
 const cv=document.createElement('canvas');cv.width=640;cv.height=180;const ctx=cv.getContext('2d');
 ctx.clearRect(0,0,cv.width,cv.height);ctx.fillStyle='rgba(36,26,16,.94)';ctx.fillRect(6,6,cv.width-12,cv.height-12);ctx.strokeStyle='#f2c66e';ctx.lineWidth=5;ctx.strokeRect(8,8,cv.width-16,cv.height-16);
 ctx.textAlign='center';ctx.textBaseline='middle';ctx.fillStyle='#ffe2a0';ctx.font='bold 42px Microsoft YaHei, sans-serif';ctx.fillText('Suisui Duck Is Here!',320,63,590);
 ctx.fillStyle='#fff4df';ctx.font='bold 23px Microsoft YaHei, sans-serif';ctx.fillText('Click the model to welcome it out of the soil',320,124,590);
 const tex=new THREE.CanvasTexture(cv);if('colorSpace' in tex&&THREE.SRGBColorSpace)tex.colorSpace=THREE.SRGBColorSpace;tex.needsUpdate=true;
 const sprite=new THREE.Sprite(new THREE.SpriteMaterial({map:tex,transparent:true,depthTest:false,depthWrite:false,toneMapped:false,opacity:.98}));sprite.scale.set(1.68,.44,1);sprite.position.set(0,1.84,0);sprite.renderOrder=993;group.add(sprite);
 group.userData.ring=ring;group.userData.ring2=ring2;group.userData.beamMat=beamMat;group.userData.ringMat=ringMat;group.userData.ringMat2=ringMat2;group.userData.sprite=sprite;group.visible=false;scene.add(group);return group;
}
function makeDuck(){if(duckTemplate){duck=duckTemplate.clone(true);duck.scale.multiplyScalar(1.4)}else{duck=createDuckGroup()}applySmoothCeramicDuckFinish(duck);duck.position.set(DUCK_X,PIT_BOTTOM_Y+.03,DUCK_Z);duck.visible=false;scene.add(duck);discoveryMarker=makeDiscoveryMarker()}
// Original uploaded Level-1 tool GLBs, embedded for a standalone HTML game.
// These assets are only used for the visible digging and conservation tools.
const LEVEL1_SHOVEL_ASSET_B64='assets/models/level1-shovel-asset-b64.glb';
const LEVEL1_BRUSH_ASSET_B64='assets/models/level1-brush-asset-b64.glb';
let level1ShovelTemplate=null,level1BrushTemplate=null;
function parseEmbeddedLevel1Tool(base64,label){
 return new Promise(async (resolve,reject)=>{
  if(!loader||!THREE){reject(new Error(label+': GLB loader not ready'));return;}
  try{
   const bytes=await takeModelBytes(base64);
   loader.parse(bytes,'',gltf=>{
    if(!gltf?.scene){reject(new Error(label+': GLB contains no scene'));return;}
    const model=gltf.scene;model.updateMatrixWorld(true);
    const bounds=new THREE.Box3().setFromObject(model);
    if(bounds.isEmpty()){reject(new Error(label+': GLB geometry empty'));return;}
    model.name=label;resolve(model);
   },reject);
  }catch(e){reject(e);}
 });
}
async function loadLevel1CustomTools(){
 const responses=await Promise.allSettled([
  parseEmbeddedLevel1Tool(LEVEL1_SHOVEL_ASSET_B64,'Level 1 · uploaded shovel'),
  parseEmbeddedLevel1Tool(LEVEL1_BRUSH_ASSET_B64,'Level 1 · uploaded conservation brush')
 ]);
 if(responses[0].status==='fulfilled')level1ShovelTemplate=responses[0].value;
 else console.error('Custom Level 1 shovel GLB failed to decode',responses[0].reason);
 if(responses[1].status==='fulfilled')level1BrushTemplate=responses[1].value;
 else console.error('Custom Level 1 brush GLB failed to decode',responses[1].reason);
}
function disposeLevel1FallbackMeshes(group){
 for(const child of [...group.children]){
  group.remove(child);
  child.traverse(node=>{if(node.isMesh){node.geometry?.dispose?.();
   const mats=Array.isArray(node.material)?node.material:[node.material];
   mats.forEach(mat=>mat?.dispose?.());
  }});
 }
}
function normalizeLevel1UploadedTool(root,targetLength,axis){
 // Model-space normalization handles the unusual KeyShot shovel coordinates and
 // the brush's baked +90-degree rotation without changing gameplay hit testing.
 root.updateMatrixWorld(true);
 const bounds=new THREE.Box3().setFromObject(root),size=bounds.getSize(new THREE.Vector3()),center=bounds.getCenter(new THREE.Vector3());
 const isShovel=axis==='shovel';
 const span=isShovel?size.y:size.y;
 if(!Number.isFinite(span)||span<.00001)throw new Error('Invalid tool geometry dimensions');
 const contents=new THREE.Group();contents.name=isShovel?'Shovel imported GLB':'Brush imported GLB';
 root.position.sub(center);contents.add(root);
 const normalized=new THREE.Group();normalized.name='Scaled uploaded tool';normalized.add(contents);
 normalized.scale.setScalar(targetLength/span);
 if(isShovel){
  // Tilt the imported shovel's long axis exactly 15 degrees above the soil plane.
  // Keep the former horizontal heading, 180-degree end-for-end flip, visual
  // scale and excavation hit point unchanged.
  const incline=Math.PI/12;
  const tiltedAxis=new THREE.Vector3(.72,0,-.69).normalize()
   .multiplyScalar(Math.cos(incline));
  tiltedAxis.y=Math.sin(incline);
  normalized.quaternion.setFromUnitVectors(
   new THREE.Vector3(0,1,0), tiltedAxis
  );
  normalized.rotateX(Math.PI);
  normalized.position.set(-.13,.055,-.13);
 }else{
  // The uploaded brush faces the wrong way: invert the visible GLB end-for-end
  // around its local horizontal axis, leaving the gameplay hit point unchanged.
  normalized.rotation.x=Math.PI;
  normalized.position.y=-.08;
 }
 return normalized;
}
function applyLevel1UploadedShovel(){
 if(!tool||!level1ShovelTemplate)return;
 try{
  const geometry=level1ShovelTemplate.clone(true);
  const replacement=normalizeLevel1UploadedTool(geometry,.68,'shovel');
  disposeLevel1FallbackMeshes(tool);
  replacement.traverse(node=>{if(node.isMesh){node.castShadow=true;node.receiveShadow=true;node.renderOrder=10;
   const mats=Array.isArray(node.material)?node.material:[node.material];
   mats.forEach(mat=>{if(mat){mat.side=THREE.DoubleSide;mat.needsUpdate=true;}});
  }});
  tool.add(replacement);tool.userData.uploadedTool='铲子.glb';updateLevel1ShovelVisualInset();
 }catch(e){console.warn('Could not place the uploaded shovel in Level 1',e);}
}
function applyLevel1UploadedBrush(group){
 if(!group||!level1BrushTemplate)return;
 try{
  const geometry=level1BrushTemplate.clone(true);
  // The brush gets rebuilt after every reset: clone mesh resources because
  // clearDuckCleaningState() disposes the previous cleaning brush geometry.
  geometry.traverse(node=>{if(!node.isMesh)return;
   if(node.geometry)node.geometry=node.geometry.clone();
   if(Array.isArray(node.material))node.material=node.material.map(mat=>mat?.clone?.()||mat);
   else if(node.material)node.material=node.material.clone();
  });
  const replacement=normalizeLevel1UploadedTool(geometry,.39,'brush');
  // This imported brush is one opaque mesh. Drawing it with depth testing
  // disabled used to expose the bristles/ferrule behind the outer surface.
  // Reset the already-rendered duck's depth immediately before drawing the
  // brush, then allow normal depth testing + writing WITHIN the brush itself.
  // It stays visible in front of the duck, but its solid shell occludes its
  // own internal triangles (no x-ray / show-through).
  const overlayDepthState={lastFrame:-1};
  replacement.traverse(node=>{if(node.isMesh){node.castShadow=false;node.receiveShadow=false;node.renderOrder=120;
   const mats=Array.isArray(node.material)?node.material:[node.material];
   mats.forEach(mat=>{if(mat){mat.depthTest=true;mat.depthWrite=true;mat.side=THREE.FrontSide;mat.needsUpdate=true;}});
   node.onBeforeRender=(activeRenderer)=>{
    const frame=activeRenderer.info.render.frame;
    if(frame!==overlayDepthState.lastFrame){activeRenderer.clearDepth();overlayDepthState.lastFrame=frame;}
   };
  }});
  disposeLevel1FallbackMeshes(group);group.add(replacement);
  group.userData.uploadedTool='刷子.glb';
 }catch(e){console.warn('Could not place the uploaded cleaning brush in Level 1',e);}
}


// Level 1 shovel: keep the ENTIRE visible tool (not just its excavation point)
// inside the rectangular soil pit, in both mouse and camera modes.
let level1ShovelVisualInset = DIG_RADIUS + .08;
function updateLevel1ShovelVisualInset(){
 if(!tool || !THREE)return;
 tool.updateWorldMatrix(true,true);
 const bounds=new THREE.Box3().setFromObject(tool);
 if(bounds.isEmpty())return;
 const rx=Math.max(Math.abs(bounds.min.x-tool.position.x),Math.abs(bounds.max.x-tool.position.x));
 const rz=Math.max(Math.abs(bounds.min.z-tool.position.z),Math.abs(bounds.max.z-tool.position.z));
 // Conservative horizontal radius remains safe when the shovel rotates during strokes.
 level1ShovelVisualInset=Math.min(HALF_D-.43-.15,Math.max(DIG_RADIUS+.08,Math.hypot(rx,rz)+.06));
}
function placeLevel1ShovelInsidePit(x,z){
 if(!tool || !THREE)return;
 const inset=level1ShovelVisualInset;
 // Stay inside the visible gold-lined soil pit, including the shovel’s rotated outline.
 const edgeX=HALF_W-.43, edgeZ=HALF_D-.43;
 const sx=THREE.MathUtils.clamp(x,-edgeX+inset,edgeX-inset);
 const sz=THREE.MathUtils.clamp(z,-edgeZ+inset,edgeZ-inset);
 const y=toolHeightAt(sx,sz);
 tool.position.set(sx,y,sz);
 tool.visible=true;
 if(brushRing){brushRing.position.set(sx,y-.04,sz);brushRing.visible=true;}
}

function makeTool(){tool=new THREE.Group();const metal=new THREE.MeshStandardMaterial({color:'#808b83',metalness:.55,roughness:.35}),edgeMat=new THREE.MeshStandardMaterial({color:'#d5d6cb',metalness:.62,roughness:.28}),wood=new THREE.MeshStandardMaterial({color:'#87603c',roughness:.78}),grip=new THREE.MeshStandardMaterial({color:'#3a4c3d',roughness:.8});const sh=new THREE.Shape();sh.moveTo(-.2,-.1);sh.lineTo(.2,-.1);sh.lineTo(.17,.15);sh.lineTo(.06,.3);sh.lineTo(-.06,.3);sh.lineTo(-.17,.15);sh.closePath();const blade=new THREE.Mesh(new THREE.ShapeGeometry(sh),metal);blade.rotation.x=-Math.PI/2;blade.position.set(0,0,.12);tool.add(blade);const lip=new THREE.Mesh(new THREE.BoxGeometry(.34,.025,.035),edgeMat);lip.position.set(0,-.01,.025);tool.add(lip);const shaft=new THREE.Mesh(new THREE.CylinderGeometry(.035,.045,.78,32,2),wood);shaft.rotation.x=Math.PI/2;shaft.position.set(0,.03,-.38);shaft.castShadow=true;tool.add(shaft);const hand=new THREE.Mesh(new THREE.CylinderGeometry(.045,.055,.2,32,2),grip);hand.rotation.x=Math.PI/2;hand.position.set(0,.03,-.8);tool.add(hand);tool.position.set(0,.43,0);tool.visible=false;tool.traverse(o=>{if(o.isMesh)o.renderOrder=10});scene.add(tool);applyLevel1UploadedShovel();brushRing=new THREE.Mesh(new THREE.RingGeometry(DIG_RADIUS*.82,DIG_RADIUS,52),new THREE.MeshBasicMaterial({color:'#fff0a8',transparent:true,opacity:.9,side:THREE.DoubleSide,depthTest:false}));brushRing.rotation.x=-Math.PI/2;brushRing.position.y=.39;brushRing.renderOrder=11;brushRing.visible=false;scene.add(brushRing);updateLevel1ShovelVisualInset()}
function makeSiteLabel(text, width=320, height=96){
 // Render labels at 4x texture resolution, then use a larger but still proportionate world-space sign.
 const textureScale=4,c=document.createElement('canvas');c.width=width*textureScale;c.height=height*textureScale;const ctx=c.getContext('2d');ctx.scale(textureScale,textureScale);
 // Keep generous horizontal and vertical safe zones; adjust type to each sign's available space.
 const insetX=Math.max(12,width*.055),insetY=Math.max(7,height*.10);
 ctx.fillStyle='rgba(36,29,21,.92)';ctx.fillRect(0,0,width,height);
 ctx.strokeStyle='#c6a875';ctx.lineWidth=2.2;ctx.strokeRect(1.5,1.5,width-3,height-3);
 ctx.fillStyle='#fff0cf';ctx.textAlign='center';ctx.textBaseline='middle';ctx.lineJoin='round';ctx.lineCap='round';
 let fontSize=Math.min(50,height*.56);ctx.font=`700 ${fontSize}px Inter, "Microsoft YaHei", Arial, sans-serif`;
 while(fontSize>16&&ctx.measureText(text).width>width-insetX*2){fontSize-=1;ctx.font=`700 ${fontSize}px Inter, "Microsoft YaHei", Arial, sans-serif`;}
 // A restrained dark stroke improves legibility against bright scenery without making the letters fuzzy.
 ctx.strokeStyle='rgba(18,13,9,.88)';ctx.lineWidth=Math.max(1,fontSize*.045);ctx.strokeText(text,width/2,height/2,width-insetX*2);
 ctx.fillStyle='#fff0cf';ctx.fillText(text,width/2,height/2,width-insetX*2);
 const texture=new THREE.CanvasTexture(c);texture.needsUpdate=true;texture.generateMipmaps=true;texture.minFilter=THREE.LinearMipmapLinearFilter;texture.magFilter=THREE.LinearFilter;
 if('colorSpace' in texture&&THREE.SRGBColorSpace)texture.colorSpace=THREE.SRGBColorSpace;else if('encoding' in texture&&THREE.sRGBEncoding)texture.encoding=THREE.sRGBEncoding;
 const sprite=new THREE.Sprite(new THREE.SpriteMaterial({map:texture,transparent:true,depthTest:false,depthWrite:false,toneMapped:false,opacity:1}));
 sprite.scale.set(width/250*.68,height/100*.27,1);sprite.renderOrder=120;return sprite;
}

// v4.4 performance: merge immutable scenery meshes by material into fewer GPU draw calls.
// This preserves source geometry, UVs, normals, material settings, and the configured render order.
function mergeStaticSceneRange(startIndex){
 if(!THREE||!scene)return;
 scene.updateMatrixWorld(true);
 const source=scene.children.slice(startIndex),buckets=new Map(),prepared=[];
 for(const obj of source){
  const mat=obj.material;
  if(!obj.isMesh||obj.isInstancedMesh||obj.isSkinnedMesh||!obj.geometry||!mat||Array.isArray(mat))continue;
  if(mat.transparent||mat.opacity<.999||mat.depthWrite===false||mat.alphaTest>0||mat.wireframe||obj.geometry.morphAttributes&&Object.keys(obj.geometry.morphAttributes).some(k=>obj.geometry.morphAttributes[k]?.length))continue;
  obj.updateMatrixWorld(true);
  const transformed=obj.geometry.clone();transformed.applyMatrix4(obj.matrixWorld);
  let geo=transformed;
  if(transformed.index){geo=transformed.toNonIndexed();transformed.dispose();}
  const attrs=Object.keys(geo.attributes).sort();
  const signature=attrs.map(k=>{const a=geo.attributes[k];return `${k}:${a.itemSize}:${a.normalized}:${a.array.constructor.name}`}).join('|');
  const key=`${mat.uuid}|${obj.renderOrder||0}|${signature}`;
  if(!buckets.has(key))buckets.set(key,{material:mat,renderOrder:obj.renderOrder||0,attributes:attrs,geometries:[],objects:[],signature});
  const bucket=buckets.get(key);bucket.geometries.push(geo);bucket.objects.push(obj);prepared.push(geo);
 }
 let mergedCount=0,removedObjects=0;
 for(const bucket of buckets.values()){
  if(bucket.objects.length<3){for(const g of bucket.geometries)g.dispose();continue;}
  try{
   const merged=new THREE.BufferGeometry();
   for(const name of bucket.attributes){
    const first=bucket.geometries[0].attributes[name];
    const total=bucket.geometries.reduce((n,g)=>n+g.attributes[name].array.length,0);
    const array=new first.array.constructor(total);let offset=0;
    for(const g of bucket.geometries){const a=g.attributes[name].array;array.set(a,offset);offset+=a.length;}
    merged.setAttribute(name,new THREE.BufferAttribute(array,first.itemSize,first.normalized));
   }
   merged.clearGroups();merged.computeBoundingBox();merged.computeBoundingSphere();
   const batch=new THREE.Mesh(merged,bucket.material);batch.name='BatchedStaticScenery';batch.renderOrder=bucket.renderOrder;batch.castShadow=true;batch.receiveShadow=true;batch.frustumCulled=true;
   const layers=bucket.objects[0].layers;if(layers)batch.layers.mask=layers.mask;
   scene.add(batch);
   const uniqueGeometry=new Set();
   for(const obj of bucket.objects){scene.remove(obj);if(obj.geometry&&!uniqueGeometry.has(obj.geometry)){uniqueGeometry.add(obj.geometry);obj.geometry.dispose();}removedObjects++;}
   for(const g of bucket.geometries)g.dispose();mergedCount++;
  }catch(err){
   console.warn('Static scenery batching skipped for one material group:',err);
   for(const g of bucket.geometries)g.dispose();
  }
 }
 if(removedObjects)console.info(`Optimized static scenery: merged ${removedObjects} meshes into ${mergedCount} draw batches.`);
}

function makeArchaeologyEnvironment(){
 const staticBatchStart=scene.children.length;
 const groundY=SURFACE_Y-.035;
 const woodTex=makeWoodGrainTexture(),clothTex=makeWovenTexture(),metalTex=makeScratchedMetalTexture();
 const wood=new THREE.MeshStandardMaterial({color:'#b18a5c',roughness:.88});addSurfaceMaps(wood,woodTex,.035);
 const woodLight=new THREE.MeshStandardMaterial({color:'#c7a071',roughness:.82});addSurfaceMaps(woodLight,woodTex,.025);
 const woodDark=new THREE.MeshStandardMaterial({color:'#4b3424',roughness:.94});addSurfaceMaps(woodDark,woodTex,.018);
 const canvasMat=new THREE.MeshStandardMaterial({color:'#9a9b78',map:clothTex,bumpMap:clothTex,bumpScale:.018,roughness:1,side:THREE.DoubleSide});
 const metal=new THREE.MeshStandardMaterial({color:'#92958c',map:metalTex,bumpMap:metalTex,bumpScale:.008,metalness:.42,roughness:.58});
 const paper=new THREE.MeshStandardMaterial({color:'#d8c9a8',roughness:1,side:THREE.DoubleSide});
 const flagRed=new THREE.MeshStandardMaterial({color:'#a54f32',roughness:1,side:THREE.DoubleSide});
 const flagOchre=new THREE.MeshStandardMaterial({color:'#c29854',roughness:1,side:THREE.DoubleSide});
 const siteY=groundY;
 const addBox=(w,h,d,x,y,z,mat,opts={})=>{const m=new THREE.Mesh(new THREE.BoxGeometry(w,h,d),mat);m.position.set(x,y,z);m.rotation.set(opts.rx||0,opts.ry||0,opts.rz||0);m.castShadow=opts.cast!==false;m.receiveShadow=opts.receive!==false;scene.add(m);return m};
 const addCylinder=(rt,rb,h,x,y,z,mat,segments=36)=>{const m=new THREE.Mesh(new THREE.CylinderGeometry(rt,rb,h,segments),mat);m.position.set(x,y,z);m.castShadow=true;m.receiveShadow=true;scene.add(m);return m};
 const addBetween=(a,b,r,mat)=>{const dir=new THREE.Vector3().subVectors(b,a),len=dir.length();const m=new THREE.Mesh(new THREE.CylinderGeometry(r,r,len,20,1),mat);m.position.copy(a).add(b).multiplyScalar(.5);m.quaternion.setFromUnitVectors(new THREE.Vector3(0,1,0),dir.normalize());scene.add(m);return m};
 const hideSurfaceClods=(cx,cz,halfW,halfD)=>{for(const col of soilColumns){if(!col.interactive&&Math.abs(col.x-cx)<=halfW&&Math.abs(col.z-cz)<=halfD){col.siteOverlay=true;const top=col.layers[0];if(top)writeSoilInstance(top,false)}}};
 // A compact field sorting station sits outside the digging grid, not on the excavation surface.
 const tableX=-HALF_W-1.55,tableZ=.8,tableW=2.45,tableD=1.45,tableTopY=siteY+.43;
 hideSurfaceClods(tableX,tableZ,tableW*.58,tableD*.62);
 // Table top and four timber legs.
 addBox(tableW,.105,tableD,tableX,tableTopY,tableZ,woodLight);
 for(const dx of [-1,1])for(const dz of [-1,1])addBox(.105,.42,.105,tableX+dx*(tableW/2-.16),siteY+.21,tableZ+dz*(tableD/2-.14),wood);
 addBox(tableW*.83,.07,.09,tableX,siteY+.20,tableZ-tableD*.36,wood);
 addBox(tableW*.83,.07,.09,tableX,siteY+.20,tableZ+tableD*.36,wood);
 // Five-piece porcelain registration display with a dark padded bed and raised wooden rails.
 const trayX=tableX+.14,trayZ=tableZ-.10;
 addBox(1.94,.065,1.16,trayX,siteY+.505,trayZ,woodDark);
 addBox(1.84,.025,1.06,trayX,siteY+.548,trayZ,new THREE.MeshStandardMaterial({color:'#282019',roughness:1}));
 addBox(1.94,.10,.07,trayX,siteY+.57,trayZ-.545,woodLight);
 addBox(1.94,.10,.07,trayX,siteY+.57,trayZ+.545,woodLight);
 addBox(.07,.10,1.08,trayX-.935,siteY+.57,trayZ,woodLight);
 addBox(.07,.10,1.08,trayX+.935,siteY+.57,trayZ,woodLight);
 // Five low circular rests keep the recovered vessels separated and upright.
 const restMat=new THREE.MeshStandardMaterial({color:'#453529',roughness:.88});
 const restSlots=[[-.52,-.25],[0,-.25],[.52,-.25],[-.26,.25],[.26,.25]];
 for(const [dx,dz] of restSlots){
  const rest=new THREE.Mesh(new THREE.CylinderGeometry(.19,.20,.025,40),restMat);
  rest.position.set(trayX+dx,siteY+.575,trayZ+dz);rest.receiveShadow=true;scene.add(rest);
  const rim=new THREE.Mesh(new THREE.TorusGeometry(.18,.012,8,40),woodLight);
  rim.rotation.x=Math.PI/2;rim.position.set(trayX+dx,siteY+.59,trayZ+dz);scene.add(rim);
 }
 collectionTray={x:trayX,z:trayZ,y:siteY+.59};
 collectionTrayLabel=makeSiteLabel('FINDS · Registration Display',440,90);collectionTrayLabel.position.set(trayX,siteY+.94,trayZ-.66);collectionTrayLabel.scale.set(1.22,.31,1);scene.add(collectionTrayLabel);
 // Right-side display pedestal: a larger, museum-like plinth, deliberately distinct from the flat fragment tray.
 const duckStandX=HALF_W+.95,duckStandZ=.82;hideSurfaceClods(duckStandX,duckStandZ,1.10,.95);
 const brass=new THREE.MeshStandardMaterial({color:'#b88a4c',metalness:.48,roughness:.38});
 const darkStone=new THREE.MeshStandardMaterial({color:'#32281e',roughness:.72,metalness:.05});
 const displayVelvet=new THREE.MeshStandardMaterial({color:'#596448',roughness:.95});
 addCylinder(.79,.88,.20,duckStandX,siteY+.10,duckStandZ,woodDark,32);
 addCylinder(.84,.84,.045,duckStandX,siteY+.205,duckStandZ,brass,32);
 addCylinder(.62,.76,.40,duckStandX,siteY+.425,duckStandZ,wood,24);
 addCylinder(.68,.68,.055,duckStandX,siteY+.655,duckStandZ,brass,32);
 addCylinder(.78,.72,.13,duckStandX,siteY+.748,duckStandZ,darkStone,32);
 addCylinder(.62,.62,.045,duckStandX,siteY+.835,duckStandZ,brass,32);
 addCylinder(.57,.57,.045,duckStandX,siteY+.878,duckStandZ,displayVelvet,32);
 // Fine metal studs and concentric rings give the display platform a more crafted, museum-object feel.
 const rim1=new THREE.Mesh(new THREE.TorusGeometry(.71,.018,16,80),brass);rim1.rotation.x=Math.PI/2;rim1.position.set(duckStandX,siteY+.817,duckStandZ);scene.add(rim1);
 const rim2=new THREE.Mesh(new THREE.TorusGeometry(.57,.012,16,80),woodLight);rim2.rotation.x=Math.PI/2;rim2.position.set(duckStandX,siteY+.901,duckStandZ);scene.add(rim2);
 for(let i=0;i<8;i++){const a=i*Math.PI/4;const stud=new THREE.Mesh(new THREE.SphereGeometry(.028,24,16),brass);stud.position.set(duckStandX+Math.cos(a)*.72,siteY+.82,duckStandZ+Math.sin(a)*.72);scene.add(stud)}
 const standFront=addBox(.94,.22,.055,duckStandX,siteY+.46,duckStandZ+.62,woodDark,{cast:false});
 const standPlaque=makeSiteLabel('Artifact Display · Suisui Duck',380,84);standPlaque.position.set(duckStandX,siteY+1.17,duckStandZ+.56);standPlaque.scale.set(1.19,.28,1);scene.add(standPlaque);
 duckDisplay={x:duckStandX,z:duckStandZ,y:siteY+.91,standTop:siteY+.90,label:standPlaque};
 // Paper specimen tags, a graphite pencil, and a soft excavation brush on the work table.
 const tag1=addBox(.34,.012,.21,trayX+.98,siteY+.50,tableZ-.22,paper,{rz:-.08,cast:false});
 addBox(.26,.009,.018,trayX+.98,siteY+.511,tableZ-.25,flagRed,{cast:false});
 addBox(.22,.009,.012,trayX+.98,siteY+.511,tableZ-.20,woodLight,{cast:false});
 const pencil=addCylinder(.018,.018,.48,trayX+.98,siteY+.53,tableZ+.27,woodDark,8);pencil.rotation.z=Math.PI/2;
 const brushHandle=addCylinder(.035,.035,.42,trayX-.95,siteY+.54,tableZ+.24,woodLight,10);brushHandle.rotation.z=Math.PI/2;
 const bristles=addCylinder(.075,.055,.18,trayX-1.19,siteY+.54,tableZ+.24,paper,10);bristles.rotation.z=Math.PI/2;
 const smallTrowel=addBox(.13,.025,.25,trayX-.91,siteY+.535,tableZ-.25,metal,{rz:-.18});
 const trowelHandle=addCylinder(.027,.035,.26,trayX-.91,siteY+.55,tableZ-.48,woodLight,8);trowelHandle.rotation.x=Math.PI/2;
 // A lidded sample crate beside the station, with separate slats to read as wood rather than a solid cube.
 const crateX=tableX-1.12,crateZ=tableZ+.10;hideSurfaceClods(crateX,crateZ,.55,.55);
 addBox(.92,.46,.78,crateX,siteY+.23,crateZ,woodDark);
 for(let i=0;i<5;i++)addBox(.16,.40,.035,crateX-.32+i*.16,siteY+.24,crateZ-.405,woodLight);
 for(let i=0;i<4;i++)addBox(.035,.40,.16,crateX-.485,siteY+.24,crateZ-.24+i*.16,woodLight);
 addBox(.96,.06,.82,crateX,siteY+.49,crateZ,wood);
 const crateLabel=makeSiteLabel('Specimen Box · 02',260,76);crateLabel.position.set(crateX,siteY+.78,crateZ-.25);crateLabel.scale.set(.77,.225,1);scene.add(crateLabel);
 // Measured scale bar on the far edge of the trench. Keep it in its own group
 // so it can be hidden during the close-up artifact-cleaning shot without hiding the rest of the site.
 const scaleZ=-HALF_D-.78,scaleX=-.65;hideSurfaceClods(scaleX,scaleZ,2.25,.20);
 measuringScaleGroup=new THREE.Group();measuringScaleGroup.name='MeasuringScale50cm';scene.add(measuringScaleGroup);
 const scaleBase=new THREE.Mesh(new THREE.BoxGeometry(3.65,.045,.16),woodDark);scaleBase.position.set(scaleX,siteY+.025,scaleZ);scaleBase.castShadow=false;scaleBase.receiveShadow=false;measuringScaleGroup.add(scaleBase);
 for(let i=0;i<10;i++){const tick=new THREE.Mesh(new THREE.BoxGeometry(.17,.018,.13),(i%2===0)?paper:woodDark);tick.position.set(scaleX-1.62+i*.36,siteY+.056,scaleZ);tick.castShadow=false;tick.receiveShadow=false;measuringScaleGroup.add(tick);}
 const scaleLabel=makeSiteLabel('Measuring Scale · 50 cm',300,72);scaleLabel.position.set(scaleX,siteY+.34,scaleZ-.25);scaleLabel.scale.set(.81,.215,1);measuringScaleGroup.add(scaleLabel);
 // Survey stakes with small numbered flags; these mark recording points rather than forming a hard pit edge.
 function stake(x,z,label,flagMat){
  addCylinder(.028,.045,.62,x,siteY+.31,z,wood,8);
  addBox(.29,.15,.018,x+.14,siteY+.52,z,flagMat,{cast:false});
  addBox(.18,.012,.02,x+.13,siteY+.53,z+.012,paper,{cast:false});
  const lbl=makeSiteLabel(label,160,64);lbl.position.set(x+.15,siteY+.70,z);lbl.scale.set(.36,.13,1);scene.add(lbl);
 }
 const stakePts=[[-HALF_W-.48,-HALF_D-.28,'A1'],[HALF_W+.48,-HALF_D-.28,'A2'],[-HALF_W-.48,HALF_D+.30,'B1'],[HALF_W+.48,HALF_D+.30,'B2'],[-HALF_W-.65,0,'C1'],[HALF_W+.65,0,'C2']];
 stakePts.forEach((p,i)=>stake(p[0],p[1],p[2],i%2?flagOchre:flagRed));
 // Thin survey cords are interrupted at the foreground, avoiding the look of a box rim.
 const cordMat=new THREE.MeshStandardMaterial({color:'#b69a6c',roughness:1});
 addBetween(new THREE.Vector3(-HALF_W-.48,siteY+.20,-HALF_D-.28),new THREE.Vector3(HALF_W+.48,siteY+.20,-HALF_D-.28),.012,cordMat);
 addBetween(new THREE.Vector3(-HALF_W-.48,siteY+.18,-HALF_D-.28),new THREE.Vector3(-HALF_W-.65,siteY+.18,HALF_D+.30),.010,cordMat);
 // A folded green ground cloth and two equipment poles hint at the wider fieldwork station.
 const tarpX=HALF_W+1.55,tarpZ=-HALF_D-.85;hideSurfaceClods(tarpX,tarpZ,1.05,.86);
 const tarp=addBox(1.95,.035,1.52,tarpX,siteY+.03,tarpZ,canvasMat,{rx:-.025,rz:.02,cast:false});
 for(let i=0;i<3;i++)addBox(1.86,.012,.025,tarpX,siteY+.052,tarpZ-.48+i*.48,woodLight,{cast:false});
 // Brush pot / small equipment bucket on the tarp.
 const bucketMat=new THREE.MeshStandardMaterial({color:'#565c4b',roughness:.7,metalness:.08});
 const bucket= new THREE.Mesh(new THREE.CylinderGeometry(.24,.19,.34,32,2,true),bucketMat);bucket.position.set(tarpX+.48,siteY+.22,tarpZ+.18);bucket.castShadow=true;scene.add(bucket);
 const bucketRim=new THREE.Mesh(new THREE.TorusGeometry(.22,.025,16,48),metal);bucketRim.rotation.x=Math.PI/2;bucketRim.position.set(tarpX+.48,siteY+.39,tarpZ+.18);scene.add(bucketRim);
 const bagMat=new THREE.MeshStandardMaterial({color:'#b5a17c',roughness:1});addBox(.36,.10,.28,tarpX-.45,siteY+.11,tarpZ+.18,bagMat,{rz:-.08});
 // Scatter a restrained number of small field stones and soil crumbs only outside the active dig grid.
 const gravelGeo=makeNaturalRockGeometry(2,.06,2);gravelGeo.scale(.07,.07,.07);const gravelColors=['#55402d','#6d5137','#403023','#7a5b3c'],gravelMats=gravelColors.map(color=>new THREE.MeshStandardMaterial({color,roughness:.98,flatShading:false}));
 for(let i=0;i<68;i++){
  let x,z,tries=0;do{x=(Math.random()-.5)*(W+6.3);z=(Math.random()-.5)*(D+6.3);tries++;}while(tries<100&&((Math.abs(x)<HALF_W+.35&&Math.abs(z)<HALF_D+.35)||(Math.abs(x-tableX)<1.55&&Math.abs(z-tableZ)<1.05)||(Math.abs(x-tarpX)<1.15&&Math.abs(z-tarpZ)<.95)||(Math.abs(x-crateX)<.7&&Math.abs(z-crateZ)<.62)||(Math.abs(x-scaleX)<2.0&&Math.abs(z-scaleZ)<.28)));
  const stone=new THREE.Mesh(gravelGeo,gravelMats[i%gravelMats.length]);stone.position.set(x,siteY+.025+Math.random()*.018,z);stone.scale.set(.5+Math.random()*1.1,.25+Math.random()*.35,.6+Math.random()*.9);stone.rotation.set(Math.random()*.25,Math.random()*6.28,Math.random()*.25);stone.castShadow=true;scene.add(stone);
 }
 mergeStaticSceneRange(staticBatchStart);
}
function makeDistantArchaeologyBackdrop(){
 const staticBatchStart=scene.children.length;
 // Quiet, low-detail context beyond the trench: dry field, spoil heaps, field tent,
 // survey board and sample crates. All meshes use simple geometry and no real-time shadows.
 const groundY=SURFACE_Y-.05;
 const fieldTexture=makeNoiseTexture('#4b3a29',['#5b4831','#382a1d','#70573a']);fieldTexture.repeat.set(14,10);fieldTexture.anisotropy=Math.min(12,renderer.capabilities.getMaxAnisotropy());
 const groundMat=new THREE.MeshStandardMaterial({color:'#766047',map:fieldTexture,bumpMap:fieldTexture,bumpScale:.055,roughness:1});
 const ground=new THREE.Mesh(new THREE.PlaneGeometry(72,40),groundMat);ground.rotation.x=-Math.PI/2;ground.position.set(0,groundY,-26.4);ground.receiveShadow=true;scene.add(ground);
 const woodTex=makeWoodGrainTexture(),clothTex=makeWovenTexture(),metalTex=makeScratchedMetalTexture();
 const wood=new THREE.MeshStandardMaterial({color:'#9c754b',roughness:.92});addSurfaceMaps(wood,woodTex,.025);
 const woodLight=new THREE.MeshStandardMaterial({color:'#bd9565',roughness:.88});addSurfaceMaps(woodLight,woodTex,.02);
 const woodDark=new THREE.MeshStandardMaterial({color:'#4a3525',roughness:.97});addSurfaceMaps(woodDark,woodTex,.016);
 const canvasOlive=new THREE.MeshStandardMaterial({color:'#909575',map:clothTex,bumpMap:clothTex,bumpScale:.014,roughness:1,side:THREE.DoubleSide});
 const canvasTan=new THREE.MeshStandardMaterial({color:'#b7a17b',map:clothTex,bumpMap:clothTex,bumpScale:.014,roughness:1,side:THREE.DoubleSide});
 const metal=new THREE.MeshStandardMaterial({color:'#858b82',map:metalTex,bumpMap:metalTex,bumpScale:.006,roughness:.68,metalness:.22});
 const paper=new THREE.MeshStandardMaterial({color:'#d8c9a8',roughness:1,side:THREE.DoubleSide});
 const red=new THREE.MeshStandardMaterial({color:'#9d4b32',roughness:1,side:THREE.DoubleSide});
 const box=(w,h,d,x,y,z,mat,rx=0,ry=0,rz=0)=>{const m=new THREE.Mesh(new THREE.BoxGeometry(w,h,d),mat);m.position.set(x,y,z);m.rotation.set(rx,ry,rz);m.castShadow=false;m.receiveShadow=false;scene.add(m);return m};
 const cylinder=(rt,rb,h,x,y,z,mat,seg=32)=>{const m=new THREE.Mesh(new THREE.CylinderGeometry(rt,rb,h,seg),mat);m.position.set(x,y,z);m.castShadow=false;m.receiveShadow=false;scene.add(m);return m};
 const between=(a,b,r,mat)=>{const dir=new THREE.Vector3().subVectors(b,a),len=dir.length();const m=new THREE.Mesh(new THREE.CylinderGeometry(r,r,len,20,1),mat);m.position.copy(a).add(b).multiplyScalar(.5);m.quaternion.setFromUnitVectors(new THREE.Vector3(0,1,0),dir.normalize());m.castShadow=false;m.receiveShadow=false;scene.add(m);return m};
 // Distant low earthen spoil heaps: subdued silhouettes, not detailed scenery.
 const hillGeo=makeNaturalHillGeometry();
 const hillMats=['#55412e','#62503a','#4b3929','#6b563c'].map((c,i)=>new THREE.MeshStandardMaterial({color:c,roughness:.98,flatShading:false,bumpMap:fieldTexture,bumpScale:.025+i*.002}));
 const hillSpecs=[[-15,-14,4.5,.62,2.2],[-9,-17,5.5,.88,2.7],[-1,-18,4.8,.58,2.0],[7,-16,5.2,.76,2.6],[15,-13,4.1,.55,2.0],[-18,-23,5.6,.78,3.1],[17,-25,6.5,.9,3.0]];
 hillSpecs.forEach((p,i)=>{const m=new THREE.Mesh(hillGeo,hillMats[i%hillMats.length]);m.position.set(p[0],groundY-.05+p[3]*.46,p[1]);m.scale.set(p[2],p[3],p[4]);m.rotation.y=i*.49;m.castShadow=true;m.receiveShadow=true;scene.add(m)});
 // A small khaki field tent at the rear-left, visible as a low-complexity silhouette.
 const tx=-5.8,tz=-10.8,tw=1.55,td=1.05;
 const shadow=new THREE.Mesh(new THREE.CircleGeometry(1,24),new THREE.MeshBasicMaterial({color:'#211a12',transparent:true,opacity:.17,depthWrite:false}));shadow.rotation.x=-Math.PI/2;shadow.position.set(tx,groundY+.008,tz);shadow.scale.set(2.4,1.55,1);shadow.renderOrder=1;scene.add(shadow);
 for(const sx of [-1,1])for(const sz of [-1,1])cylinder(.026,.034,1.42,tx+sx*tw*.82,groundY+.70,tz+sz*td*.83,metal,24);
 // Two sloping canvas roof planes and a dark rear wall form a readable field shelter.
  const roofL=box(1.83,.055,2.28,tx-.72,groundY+1.40,tz,canvasOlive,0,0,.48);
 const roofR=box(1.83,.055,2.28,tx+.72,groundY+1.40,tz,canvasTan,0,0,-.48);
 box(.08,.10,2.38,tx,groundY+1.95,tz,woodDark);
 box(.07,1.10,.05,tx,groundY+.58,tz-td*.86,wood);
 box(2.35,.82,.045,tx,groundY+.42,tz-td*.88,canvasOlive);
 between(new THREE.Vector3(tx-tw,groundY+.04,tz+td*.82),new THREE.Vector3(tx,groundY+1.96,tz+td*.82),.025,wood);
 between(new THREE.Vector3(tx+tw,groundY+.04,tz+td*.82),new THREE.Vector3(tx,groundY+1.96,tz+td*.82),.025,wood);
 // Two low spoil trays and a small sample crate outside the tent.
 function crate(cx,cz,s=1){const y=groundY;box(.78*s,.42*s,.66*s,cx,y+.21*s,cz,woodDark);for(let i=0;i<4;i++)box(.18*s,.37*s,.035*s,cx-.27*s+i*.18*s,y+.22*s,cz-.345*s,woodLight);box(.82*s,.05*s,.70*s,cx,y+.44*s,cz,wood);box(.42*s,.025*s,.24*s,cx,y+.47*s,cz,paper,0,0,-.06)}
 crate(-8.25,-8.65,.86);crate(7.95,-8.45,.92);crate(8.65,-9.2,.72);
 // Low sorting tarp and a pair of buckets beside the rear-right crates.
 box(2.1,.035,1.35,5.75,groundY+.025,-11.45,canvasOlive,.015,0,.01);
 for(let i=0;i<3;i++)box(1.95,.012,.022,5.75,groundY+.048,-11.9+i*.43,woodLight);
 const bucketMat=new THREE.MeshStandardMaterial({color:'#545b4a',roughness:.88,flatShading:false});
 for(const [x,z] of [[6.35,-11.15],[5.0,-11.2]]){cylinder(.19,.15,.31,x,groundY+.18,z,bucketMat,32);cylinder(.205,.205,.022,x,groundY+.34,z,metal,32)}
 // Field recording board and two sturdy stakes, set behind the work area.
 const bx=.15,bz=-8.55;
 for(const dx of [-.78,.78])cylinder(.042,.055,1.35,bx+dx,groundY+.63,bz,wood,28);
 box(1.95,.88,.09,bx,groundY+1.05,bz,woodDark);
 box(1.82,.75,.018,bx,groundY+1.05,bz+.055,canvasTan);
 const boardLabel=makeSiteLabel('Excavation Zone / A-03',420,96);boardLabel.position.set(bx,groundY+1.06,bz+.08);boardLabel.scale.set(1.36,.34,1);scene.add(boardLabel);
 // Survey tripod to the right: deliberately simple, recognisable as measuring equipment.
 const sx=5.2,sz=-9.1,top=new THREE.Vector3(sx,groundY+1.48,sz);
 for(const [dx,dz] of [[-.43,.30],[.43,.30],[0,-.48]])between(new THREE.Vector3(sx+dx,groundY+.05,sz+dz),top,.032,metal);
 cylinder(.13,.10,.20,sx,groundY+1.53,sz,woodDark,32);
 const scope=cylinder(.075,.075,.48,sx,groundY+1.64,sz,metal,32);scope.rotation.z=Math.PI/2;
 cylinder(.095,.095,.08,sx+.28,groundY+1.64,sz,paper,32);
 // Sparse small rocks around the distant work zone; InstancedMesh keeps the scene inexpensive.
 const rockGeo=makeNaturalRockGeometry(2,.065,4),rockMats=['#4c3a29','#66513a','#756044'].map(c=>new THREE.MeshStandardMaterial({color:c,roughness:.98,flatShading:false,bumpMap:fieldTexture,bumpScale:.018}));
 const rocks=[];for(let i=0;i<44;i++){const x=(Math.random()-.5)*34,z=-8.2-Math.random()*20;if((Math.abs(x)<HALF_W+.8&&z>-12)||(Math.abs(x-tx)<2.6&&z>tz-2.3&&z<tz+2.3))continue;rocks.push({x,z,sx:.08+Math.random()*.18,sy:.04+Math.random()*.08,sz:.07+Math.random()*.18,mat:i%rockMats.length,ry:Math.random()*Math.PI*2})}
 for(let mi=0;mi<rockMats.length;mi++){const arr=rocks.filter(r=>r.mat===mi);if(!arr.length)continue;const batch=new THREE.InstancedMesh(rockGeo,rockMats[mi],arr.length),dummy=new THREE.Object3D();batch.castShadow=true;batch.receiveShadow=true;batch.frustumCulled=false;arr.forEach((r,i)=>{dummy.position.set(r.x,groundY+r.sy*.55,r.z);dummy.scale.set(r.sx,r.sy,r.sz);dummy.rotation.set(Math.random()*.18,r.ry,Math.random()*.18);dummy.updateMatrix();batch.setMatrixAt(i,dummy.matrix)});batch.instanceMatrix.needsUpdate=true;scene.add(batch)}
 mergeStaticSceneRange(staticBatchStart);
}
function collectionSlotPosition(index){
 if(!collectionTray)return new THREE.Vector3(-HALF_W-1,SURFACE_Y+.6,0);
 const slots=[[-.52,-.25],[0,-.25],[.52,-.25],[-.26,.25],[.26,.25]];
 const [dx,dz]=slots[Math.min(index,slots.length-1)];
 return new THREE.Vector3(collectionTray.x+dx,collectionTray.y+.008,collectionTray.z+dz);
}
function collectPorcelainArtifact(artifact){
 if(!artifact||artifact.covered||artifact.collected||artifact.collecting||!collectionTray)return false;
 const inFlight=porcelainArtifacts.filter(item=>item.collecting).length,index=collectedCount+inFlight;
 artifact.collecting=true;artifact.collectionStart=performance.now();
 artifact.closeupDuration=.52;artifact.closeupHold=.34;artifact.transferDuration=.78;
 artifact.collectionDuration=artifact.closeupDuration+artifact.closeupHold+artifact.transferDuration;
 artifact.collectFrom=artifact.mesh.position.clone();artifact.collectTo=collectionSlotPosition(index);
 artifact.collectFromScale=artifact.mesh.scale.clone();artifact.collectToScale=artifact.collectFromScale.clone().multiplyScalar(.42);
 artifact.collectionFromRotation=artifact.mesh.rotation.clone();artifact.collectionTargetYaw=(index%5)*.62;
 const cameraForward=new THREE.Vector3();camera.getWorldDirection(cameraForward);
 const closeupPoint=camera.position.clone().add(cameraForward.multiplyScalar(4.55));
 closeupPoint.x=THREE.MathUtils.clamp(closeupPoint.x,-1.18,1.18);
 closeupPoint.y=SURFACE_Y+1.92;
 closeupPoint.z=THREE.MathUtils.clamp(closeupPoint.z,-1.2,1.55);
 artifact.closeupTo=closeupPoint;
 artifact.closeupScale=artifact.collectFromScale.clone().multiplyScalar(1.85);
 artifact.closeupRotation=new THREE.Euler(-.12,artifact.collectionFromRotation.y+Math.PI*1.55,.08);
 artifact.closeupNotified=false;
 status(`${artifact.title} uncovered · close-up preview`);
 toast(`${artifact.title} found! Taking a closer look.`);
 return true;
}
function updatePorcelainArtifactExposure(x,z){
 const now=performance.now();
 for(const artifact of porcelainArtifacts){
  if(artifact.collected||artifact.collecting)continue;
  const depth=artifact.column?.depth||0;
  if(artifact.covered&&depth>=artifact.coverDepth){
   artifact.covered=false;artifact.revealStart=now;artifact.mesh.visible=true;
   artifact.mesh.position.set(artifact.x,SURFACE_Y-artifact.coverDepth*SOIL_LAYER_STEP-.035,artifact.z);
   artifact.mesh.scale.setScalar(.001);
   status(`${artifact.title} revealed beneath the soil`);
  }
  if(!artifact.covered&&!artifact.revealStart){
   const distance=Math.hypot(artifact.mesh.position.x-x,artifact.mesh.position.z-z);
   if(distance<.86){if(collectPorcelainArtifact(artifact))return 1;}
  }
 }
 return 0;
}
function updatePorcelainArtifactAnimations(now){
 for(const artifact of porcelainArtifacts){
  if(artifact.covered||artifact.collected)continue;
  if(artifact.revealStart&&!artifact.collecting){
   const t=Math.min(1,(now-artifact.revealStart)/680),ease=1-Math.pow(1-t,3);
   artifact.mesh.scale.set(artifact.baseScale*ease,artifact.baseScale*artifact.scaleY*ease,artifact.baseScale*ease);
   if(t>=1)artifact.revealStart=0;
  }  if(artifact.collecting){
   const elapsed=(now-artifact.collectionStart)/1000;
   const closeupDuration=artifact.closeupDuration||.52;
   const closeupHold=artifact.closeupHold||.34;
   const transferDuration=artifact.transferDuration||.78;
   if(elapsed<=closeupDuration){
    const t=Math.min(1,elapsed/closeupDuration),ease=1-Math.pow(1-t,3);
    artifact.mesh.position.lerpVectors(artifact.collectFrom,artifact.closeupTo,ease);
    artifact.mesh.position.y+=Math.sin(t*Math.PI)*.22;
    artifact.mesh.scale.lerpVectors(artifact.collectFromScale,artifact.closeupScale,ease);
    artifact.mesh.rotation.x=artifact.collectionFromRotation.x+(artifact.closeupRotation.x-artifact.collectionFromRotation.x)*ease;
    artifact.mesh.rotation.y=artifact.collectionFromRotation.y+(artifact.closeupRotation.y-artifact.collectionFromRotation.y)*ease;
    artifact.mesh.rotation.z=artifact.collectionFromRotation.z+(artifact.closeupRotation.z-artifact.collectionFromRotation.z)*ease;
   }else if(elapsed<=closeupDuration+closeupHold){
    const holdT=(elapsed-closeupDuration)/Math.max(.001,closeupHold);
    artifact.mesh.position.copy(artifact.closeupTo);
    artifact.mesh.position.y+=Math.sin(holdT*Math.PI)*.05;
    artifact.mesh.scale.copy(artifact.closeupScale);
    artifact.mesh.rotation.copy(artifact.closeupRotation);
    artifact.mesh.rotation.y+=Math.sin(holdT*Math.PI*2)*.06;
    if(!artifact.closeupNotified){status(`${artifact.title} close-up · moving to the display stand`);artifact.closeupNotified=true;}
   }else{
    const t=Math.min(1,(elapsed-closeupDuration-closeupHold)/transferDuration),ease=t*t*(3-2*t);
    artifact.mesh.position.lerpVectors(artifact.closeupTo,artifact.collectTo,ease);
    artifact.mesh.position.y+=Math.sin(t*Math.PI)*.46;
    artifact.mesh.scale.lerpVectors(artifact.closeupScale,artifact.collectToScale,ease);
    artifact.mesh.rotation.x=artifact.closeupRotation.x*(1-ease);
    artifact.mesh.rotation.z=artifact.closeupRotation.z*(1-ease);
    artifact.mesh.rotation.y=artifact.closeupRotation.y+(artifact.collectionTargetYaw-artifact.closeupRotation.y)*ease;
    if(t>=1){
     artifact.collecting=false;artifact.collected=true;artifact.revealStart=0;
     artifact.mesh.position.copy(artifact.collectTo);artifact.mesh.rotation.set(0,artifact.collectionTargetYaw,0);
     artifact.mesh.scale.copy(artifact.collectToScale);collectedCount++;
     window.__suisuiMuseumAwardFind?.(artifact.id);
     updateProgress(true);
     status(`${artifact.title} registered · ${collectedCount}/${PORCELAIN_ARTIFACT_COUNT} porcelain vessels`);
     toast(`Collected · ${collectedCount}/${PORCELAIN_ARTIFACT_COUNT}`);
     if(collectedCount===PORCELAIN_ARTIFACT_COUNT)toast('All five artifacts found! Open a 360° view to finish Level 01.');
     // Update immediately even if a different 360° exhibit is currently open.
     updateLevel1CompletionUI();
    }
   }
  }
 }
}
function shuffleArray(items){
 const a=items.slice();for(let i=a.length-1;i>0;i--){const j=Math.floor(Math.random()*(i+1));[a[i],a[j]]=[a[j],a[i]];}return a;
}
function porcelainGlaze(color='#fffdf8',roughness=.12,map=null){
 // All five museum vessel models use one consistent plain white porcelain finish.
 // Ignore historical pigment maps and original glaze colours intentionally.
 return new THREE.MeshPhysicalMaterial({color:'#fffdf8',roughness:.12,metalness:0,clearcoat:.96,clearcoatRoughness:.075,side:THREE.DoubleSide});
}
function makePorcelainArtwork(draw,width=1024,height=512){
 const c=document.createElement('canvas');c.width=width;c.height=height;const ctx=c.getContext('2d');
 draw(ctx,width,height);
 const tex=new THREE.CanvasTexture(c);tex.wrapS=THREE.RepeatWrapping;tex.wrapT=THREE.ClampToEdgeWrapping;
 if('colorSpace' in tex&&THREE.SRGBColorSpace)tex.colorSpace=THREE.SRGBColorSpace;else if('encoding' in tex&&THREE.sRGBEncoding)tex.encoding=THREE.sRGBEncoding;
 tex.anisotropy=Math.min(12,renderer.capabilities.getMaxAnisotropy());tex.generateMipmaps=true;tex.minFilter=THREE.LinearMipmapLinearFilter;tex.magFilter=THREE.LinearFilter;return tex;
}
function porcelainDrawKeyFret(ctx,y,color='#315b91',scale=1){
 ctx.save();ctx.strokeStyle=color;ctx.lineWidth=4*scale;ctx.globalAlpha=.85;
 for(let x=-25;x<1040;x+=48*scale){ctx.strokeRect(x,y,36*scale,22*scale);ctx.beginPath();ctx.moveTo(x+8*scale,y+7*scale);ctx.lineTo(x+28*scale,y+7*scale);ctx.lineTo(x+28*scale,y+15*scale);ctx.lineTo(x+8*scale,y+15*scale);ctx.stroke();}
 ctx.restore();
}
function porcelainDrawDragon(ctx,cx,cy,scale=1,color='#244b86',variant=0){
 ctx.save();ctx.translate(cx,cy);ctx.scale(scale,scale);ctx.strokeStyle=color;ctx.fillStyle=color;ctx.lineCap='round';ctx.lineJoin='round';
 // Long, coiling five-clawed dragon: an expressive body, mane, horned head and curling tail.
 ctx.lineWidth=11;ctx.beginPath();ctx.moveTo(-150,38);ctx.bezierCurveTo(-112,-68,-42,-76,5,-6);ctx.bezierCurveTo(50,62,100,70,145,-20);ctx.stroke();
 ctx.lineWidth=4;ctx.beginPath();ctx.moveTo(-143,39);ctx.bezierCurveTo(-98,-42,-44,-48,4,-4);ctx.bezierCurveTo(52,48,97,44,138,-20);ctx.stroke();
 for(let i=0;i<15;i++){const x=-120+i*17,y=14+Math.sin(i*.48)*34;ctx.beginPath();ctx.ellipse(x,y,7,11,.45,0,Math.PI*2);ctx.stroke();}
 // Four legs with three-pronged claws each.
 for(const [x,y,dir] of [[-86,-3,-1],[-26,13,1],[45,28,-1],[95,26,1]]){ctx.lineWidth=6;ctx.beginPath();ctx.moveTo(x,y);ctx.quadraticCurveTo(x+dir*17,y+dir*20,x+dir*28,y+dir*13);ctx.stroke();for(let k=0;k<5;k++){ctx.beginPath();ctx.moveTo(x+dir*28,y+dir*13);ctx.lineTo(x+dir*(38+k*3.5),y+dir*(-5+k*5.5));ctx.stroke();}}
 // Head and whiskers.
 ctx.lineWidth=7;ctx.beginPath();ctx.moveTo(116,-22);ctx.quadraticCurveTo(142,-59,169,-43);ctx.lineTo(188,-29);ctx.lineTo(177,-8);ctx.lineTo(153,-4);ctx.lineTo(145,12);ctx.stroke();
 ctx.beginPath();ctx.moveTo(158,-42);ctx.quadraticCurveTo(151,-72,177,-82);ctx.moveTo(151,-32);ctx.quadraticCurveTo(122,-63,113,-54);ctx.stroke();
 ctx.beginPath();ctx.arc(169,-31,4,0,Math.PI*2);ctx.fill();
 ctx.lineWidth=3;ctx.beginPath();ctx.moveTo(180,-12);ctx.quadraticCurveTo(203,-1,211,-18);ctx.moveTo(178,-9);ctx.quadraticCurveTo(205,12,218,1);ctx.stroke();
 // Flame-like dorsal mane.
 for(let i=0;i<8;i++){const x=82+i*10,y=-25+Math.sin(i*.55)*16;ctx.beginPath();ctx.moveTo(x,y);ctx.quadraticCurveTo(x+9,y-22,x+18,y-28);ctx.quadraticCurveTo(x+12,y-6,x+5,y+3);ctx.stroke();}
 // A pearl and stylized cloud scrolls.
 ctx.lineWidth=5;ctx.beginPath();ctx.arc(-174,-55,12,0,Math.PI*2);ctx.stroke();
 for(const x of [-210,220]){ctx.beginPath();ctx.moveTo(x-24,55);ctx.bezierCurveTo(x-10,32,x+9,34,x+12,49);ctx.bezierCurveTo(x+33,27,x+50,48,x+34,63);ctx.bezierCurveTo(x+13,76,x-8,65,x-24,55);ctx.stroke();}
 ctx.restore();
}
function porcelainDrawLotus(ctx,x,y,size,color='#f8f1df',outline='#f8f1df'){
 ctx.save();ctx.translate(x,y);ctx.strokeStyle=outline;ctx.fillStyle=color;ctx.lineWidth=3;
 for(let i=0;i<8;i++){const a=i*Math.PI/4;ctx.save();ctx.rotate(a);ctx.beginPath();ctx.moveTo(0,0);ctx.bezierCurveTo(-size*.14,-size*.25,-size*.20,-size*.62,0,-size*.82);ctx.bezierCurveTo(size*.20,-size*.62,size*.14,-size*.25,0,0);ctx.fill();ctx.stroke();ctx.restore();}
 ctx.beginPath();ctx.arc(0,0,size*.13,0,Math.PI*2);ctx.fill();ctx.stroke();
 ctx.beginPath();ctx.moveTo(-size*.12,size*.08);ctx.quadraticCurveTo(-size*.55,size*.25,-size*.84,size*.66);ctx.moveTo(size*.12,size*.08);ctx.quadraticCurveTo(size*.55,size*.25,size*.82,size*.60);ctx.stroke();
 ctx.restore();
}
function porcelainDrawLionMask(ctx,x,y,size,color='#234c87'){
 ctx.save();ctx.translate(x,y);ctx.strokeStyle=color;ctx.fillStyle=color;ctx.lineWidth=4;ctx.lineCap='round';ctx.lineJoin='round';
 // Radial mane curls frame a compact frontal beast face, matching the painted pu-shou medallions.
 for(let i=0;i<12;i++){const a=i*Math.PI/6;ctx.save();ctx.rotate(a);ctx.beginPath();ctx.moveTo(0,-size*.38);ctx.bezierCurveTo(-size*.10,-size*.55,-size*.23,-size*.53,-size*.25,-size*.37);ctx.bezierCurveTo(-size*.18,-size*.30,-size*.10,-size*.32,0,-size*.38);ctx.stroke();ctx.restore();}
 ctx.beginPath();ctx.moveTo(-size*.28,-size*.18);ctx.quadraticCurveTo(-size*.32,-size*.48,0,-size*.46);ctx.quadraticCurveTo(size*.32,-size*.48,size*.28,-size*.18);ctx.quadraticCurveTo(size*.38,size*.12,0,size*.34);ctx.quadraticCurveTo(-size*.38,size*.12,-size*.28,-size*.18);ctx.fill();
 ctx.fillStyle='#f6f1e5';ctx.beginPath();ctx.ellipse(-size*.105,-size*.12,size*.075,size*.065,0,0,Math.PI*2);ctx.ellipse(size*.105,-size*.12,size*.075,size*.065,0,0,Math.PI*2);ctx.fill();
 ctx.fillStyle=color;ctx.beginPath();ctx.arc(-size*.105,-size*.12,size*.028,0,Math.PI*2);ctx.arc(size*.105,-size*.12,size*.028,0,Math.PI*2);ctx.fill();
 ctx.beginPath();ctx.moveTo(-size*.105,size*.015);ctx.quadraticCurveTo(0,-size*.07,size*.105,size*.015);ctx.quadraticCurveTo(size*.09,size*.15,0,size*.18);ctx.quadraticCurveTo(-size*.09,size*.15,-size*.105,size*.015);ctx.fill();
 ctx.strokeStyle='#f6f1e5';ctx.lineWidth=3;ctx.beginPath();ctx.moveTo(-size*.10,size*.20);ctx.quadraticCurveTo(0,size*.26,size*.10,size*.20);ctx.stroke();
 ctx.restore();
}
function porcelainDrawDuck(ctx,x,y,size,fill,outline='#24538b'){
 ctx.save();ctx.translate(x,y);ctx.strokeStyle=outline;ctx.fillStyle=fill;ctx.lineWidth=4;
 ctx.beginPath();ctx.moveTo(-size*.58,size*.10);ctx.quadraticCurveTo(-size*.55,-size*.28,-size*.10,-size*.28);ctx.quadraticCurveTo(size*.18,-size*.28,size*.30,-size*.05);ctx.quadraticCurveTo(size*.64,size*.04,size*.72,size*.28);ctx.quadraticCurveTo(size*.28,size*.32,-size*.12,size*.26);ctx.quadraticCurveTo(-size*.50,size*.32,-size*.58,size*.10);ctx.fill();ctx.stroke();
 ctx.beginPath();ctx.moveTo(size*.15,-size*.18);ctx.quadraticCurveTo(size*.18,-size*.60,size*.42,-size*.55);ctx.quadraticCurveTo(size*.65,-size*.50,size*.54,-size*.29);ctx.stroke();
 ctx.beginPath();ctx.arc(size*.48,-size*.48,size*.06,0,Math.PI*2);ctx.fillStyle=outline;ctx.fill();
 ctx.beginPath();ctx.moveTo(size*.57,-size*.36);ctx.lineTo(size*.78,-size*.30);ctx.lineTo(size*.60,-size*.24);ctx.fillStyle='#b96a42';ctx.fill();ctx.stroke();
 ctx.beginPath();ctx.moveTo(-size*.22,size*.02);ctx.quadraticCurveTo(0,size*.18,size*.25,size*.04);ctx.stroke();ctx.restore();
}
function porcelainBodyArtwork(kind){
 return makePorcelainArtwork((ctx,w,h)=>{
  ctx.fillStyle='#f7f3e8';ctx.fillRect(0,0,w,h);
  if(kind==='goJar'){
   // A single large coiling dragon wraps around the drum-shaped jar, framed by restrained bands.
   porcelainDrawKeyFret(ctx,28,'#274d86',.82);porcelainDrawKeyFret(ctx,h-52,'#274d86',.82);
   porcelainDrawDragon(ctx,w*.52,h*.53,1.48,'#1d4b8d');
   ctx.strokeStyle='#315a91';ctx.lineWidth=4;ctx.beginPath();ctx.moveTo(0,92);ctx.lineTo(w,92);ctx.moveTo(0,h-92);ctx.lineTo(w,h-92);ctx.stroke();
  }else if(kind==='redLotus'){
   ctx.fillStyle='#a63a32';ctx.fillRect(0,0,w,h);
   // White-reserve scrolling lotus on a copper-red ground, with a formal rim band.
   porcelainDrawKeyFret(ctx,30,'#f4e7cf',.86);porcelainDrawKeyFret(ctx,h-54,'#f4e7cf',.86);
   ctx.strokeStyle='#f3e6ca';ctx.fillStyle='#f3e6ca';ctx.lineWidth=7;ctx.globalAlpha=.98;
   ctx.beginPath();ctx.moveTo(-40,350);ctx.bezierCurveTo(150,215,270,410,470,272);ctx.bezierCurveTo(650,145,760,382,1080,205);ctx.stroke();
   for(const x of [145,390,650,900]){
    porcelainDrawLotus(ctx,x,245+(x%2)*24,76,'#f5ead4','#f5ead4');
    ctx.beginPath();ctx.ellipse(x-62,323,49,18,-.48,0,Math.PI*2);ctx.ellipse(x+65,300,46,17,.48,0,Math.PI*2);ctx.fill();
    ctx.beginPath();ctx.moveTo(x-100,365);ctx.quadraticCurveTo(x,300,x+100,365);ctx.stroke();
   }
   ctx.globalAlpha=1;
  }else if(kind==='cricketJar'){
   porcelainDrawKeyFret(ctx,28,'#28528b',.78);porcelainDrawKeyFret(ctx,h-50,'#28528b',.78);
   // The jar's named walking-dragon band is continuous rather than a row of unrelated emblems.
   porcelainDrawDragon(ctx,w*.52,h*.53,1.48,'#264e87');
   ctx.strokeStyle='#45669b';ctx.lineWidth=3;for(let y of [92,h-92]){ctx.beginPath();ctx.moveTo(0,y);ctx.lineTo(w,y);ctx.stroke();}
  }else if(kind==='puShouDragonJar'){
   // Four painted lion-mask pu-shou alternate with cloud heads at the shoulder.
   porcelainDrawKeyFret(ctx,26,'#244a81',.82);
   for(const x of [128,384,640,896]){
    porcelainDrawLionMask(ctx,x,145,74,'#244c86');
   }
   ctx.save();ctx.fillStyle='#244c86';ctx.strokeStyle='#244c86';ctx.textAlign='center';ctx.textBaseline='middle';ctx.font='bold 24px serif';ctx.fillText('Xuande Reign Mark',w*.5,220);ctx.restore();
   // Cloud heads and the coiling five-clawed dragon form a continuous register around the belly.
   ctx.lineWidth=5;ctx.strokeStyle='#31588d';
   for(const x of [0,256,512,768,1024]){
    ctx.beginPath();ctx.moveTo(x-58,250);ctx.bezierCurveTo(x-40,226,x-15,230,x-4,250);ctx.bezierCurveTo(x+12,223,x+48,232,x+56,252);ctx.stroke();
   }
   porcelainDrawDragon(ctx,w*.52,h*.59,1.50,'#1f4b87');
   // A cobalt lotus-petal collar encircles the lower belly and the broad foot.
   ctx.save();ctx.strokeStyle='#244c86';ctx.fillStyle='rgba(36,76,134,.12)';ctx.lineWidth=5;
   for(let i=0;i<18;i++){const x=i*w/18;ctx.beginPath();ctx.moveTo(x,h-20);ctx.bezierCurveTo(x-17,h-82,x-12,h-116,x+0,h-135);ctx.bezierCurveTo(x+14,h-111,x+18,h-78,x+w/18,h-20);ctx.fill();ctx.stroke();}
   porcelainDrawKeyFret(ctx,h-12,'#244c86',.62);ctx.restore();
  }else if(kind==='doucaiExterior'){
   // A repeat band of lotus, water plants and small ducks runs around the outside wall.
   ctx.strokeStyle='#2d568b';ctx.lineWidth=5;
   for(let i=0;i<4;i++){
    const x=125+i*260;
    porcelainDrawLotus(ctx,x,245,58,i%2?'#c45c49':'#d19b51','#2d568b');
    ctx.fillStyle='#819a70';ctx.strokeStyle='#2d568b';
    for(let j=0;j<3;j++){ctx.beginPath();ctx.ellipse(x-40+j*38,330+(j%2)*10,27,12,(j-1)*.3,0,Math.PI*2);ctx.fill();ctx.stroke();}
    porcelainDrawDuck(ctx,x+95,260,48,'#9b6e4b','#2d568b');
   }
   porcelainDrawKeyFret(ctx,h-45,'#2d568b',.72);
  }
 },1024,512);
}
function porcelainMedallionArtwork(kind){
 return makePorcelainArtwork((ctx,w,h)=>{
  ctx.fillStyle='#faf6eb';ctx.fillRect(0,0,w,h);ctx.strokeStyle='#2e558d';ctx.lineWidth=10;ctx.beginPath();ctx.arc(w/2,h/2,Math.min(w,h)*.46,0,Math.PI*2);ctx.stroke();
  ctx.lineWidth=3;ctx.beginPath();ctx.arc(w/2,h/2,Math.min(w,h)*.40,0,Math.PI*2);ctx.stroke();
  if(kind==='goJarLid'){
   // A central cross-vajra medallion and eight small radiating emblems.
   const cx=w/2,cy=h/2;ctx.lineWidth=7;ctx.strokeStyle='#244d88';ctx.fillStyle='#244d88';
   for(let i=0;i<8;i++){const a=i*Math.PI/4;ctx.save();ctx.translate(cx+Math.cos(a)*145,cy+Math.sin(a)*145);ctx.rotate(a);ctx.strokeRect(-16,-16,32,32);ctx.beginPath();ctx.moveTo(-24,0);ctx.lineTo(24,0);ctx.moveTo(0,-24);ctx.lineTo(0,24);ctx.stroke();ctx.restore();}
   ctx.save();ctx.translate(cx,cy);ctx.strokeRect(-48,-48,96,96);ctx.beginPath();ctx.moveTo(-72,0);ctx.lineTo(72,0);ctx.moveTo(0,-72);ctx.lineTo(0,72);ctx.stroke();ctx.beginPath();ctx.arc(0,0,17,0,Math.PI*2);ctx.fill();ctx.restore();
  }else{ 
   porcelainDrawDragon(ctx,w/2,h/2,.55,'#244d88');
  }
 },512,512);
}
function porcelainDoucaiDishArtwork(){
 return makePorcelainArtwork((ctx,w,h)=>{
  ctx.fillStyle='#fbf7ec';ctx.fillRect(0,0,w,h);
  // Double cobalt rings echo the inner boundary of the dish well.
  ctx.strokeStyle='#244f87';ctx.lineWidth=10;ctx.beginPath();ctx.arc(w/2,h/2,Math.min(w,h)*.475,0,Math.PI*2);ctx.stroke();
  ctx.lineWidth=3;ctx.beginPath();ctx.arc(w/2,h/2,Math.min(w,h)*.435,0,Math.PI*2);ctx.stroke();
  // Three bold iron-red lotus blooms dominate the centre, with three green leaf groups.
  const lotusXs=[145,256,367];
  lotusXs.forEach((x,i)=>{
   porcelainDrawLotus(ctx,x,246,67,'#bd5745','#244f87');
   ctx.fillStyle='#78966a';ctx.strokeStyle='#244f87';ctx.lineWidth=4;
   for(let j=0;j<3;j++){const lx=x-30+j*30,ly=320+(j%2)*12;ctx.beginPath();ctx.ellipse(lx,ly,24,12,(j-1)*.36,0,Math.PI*2);ctx.fill();ctx.stroke();}
   ctx.beginPath();ctx.moveTo(x,290);ctx.quadraticCurveTo(x+((i-1)*28),348,x+((i-1)*40),390);ctx.stroke();
  });
  // Two airborne mandarin ducks are placed above and below the lotus pond, not swimming in it.
  porcelainDrawDuck(ctx,256,105,72,'#b76443','#244f87');
  ctx.save();ctx.translate(256,405);ctx.rotate(Math.PI);porcelainDrawDuck(ctx,0,0,72,'#aab07a','#244f87');ctx.restore();
  // Small cobalt water-scrolls and grass marks fill the negative spaces.
  ctx.strokeStyle='#365f91';ctx.lineWidth=3;
  for(const y of [360,378]){ctx.beginPath();ctx.moveTo(64,y);ctx.bezierCurveTo(105,y-13,135,y+13,176,y);ctx.bezierCurveTo(220,y-13,248,y+13,290,y);ctx.bezierCurveTo(334,y-12,365,y+12,408,y);ctx.stroke();}
  for(const x of [82,430]){ctx.beginPath();ctx.moveTo(x,290);ctx.quadraticCurveTo(x-16,260,x+2,233);ctx.moveTo(x+12,298);ctx.quadraticCurveTo(x+28,274,x+19,250);ctx.stroke();}
 },512,512);
}
function addPorcelainLathe(group,profile,material,segments=64){
 const geometry=new THREE.LatheGeometry(profile.map(([r,y])=>new THREE.Vector2(r,y)),segments);
 geometry.computeVertexNormals();const mesh=new THREE.Mesh(geometry,material);mesh.castShadow=true;mesh.receiveShadow=true;group.add(mesh);return mesh;
}
function addPorcelainRing(group,radius,y,tube,material){
 const ring=new THREE.Mesh(new THREE.TorusGeometry(radius,tube,10,56),material);
 ring.rotation.x=Math.PI/2;ring.position.y=y;ring.castShadow=true;ring.receiveShadow=true;group.add(ring);return ring;
}
function addPorcelainFlower(group,x,y,z,size,petalMaterial,centerMaterial){
 const flower=new THREE.Group();flower.position.set(x,y,z);group.add(flower);
 const petalGeo=new THREE.SphereGeometry(1,14,10);
 for(let i=0;i<5;i++){
  const a=i*Math.PI*2/5,petal=new THREE.Mesh(petalGeo,petalMaterial);
  petal.position.set(Math.cos(a)*size*.34,Math.sin(a)*size*.34,0);
  petal.scale.set(size*.31,size*.48,size*.11);petal.rotation.z=a+Math.PI/2;
  flower.add(petal);
 }
 const centre=new THREE.Mesh(new THREE.SphereGeometry(size*.17,14,10),centerMaterial);centre.position.z=size*.07;flower.add(centre);
 return flower;
}
function addPorcelainLeaf(group,x,y,z,scale,material,angle=0){
 const leaf=new THREE.Mesh(new THREE.SphereGeometry(1,14,10),material);
 leaf.position.set(x,y,z);leaf.scale.set(scale*.30,scale,scale*.10);leaf.rotation.z=angle;group.add(leaf);return leaf;
}
function porcelainTube(parent,points,radius,material,segments=36){
 const curve=new THREE.CatmullRomCurve3(points.map(p=>new THREE.Vector3(p[0],p[1],p[2])));
 const mesh=new THREE.Mesh(new THREE.TubeGeometry(curve,segments,radius,12,false),material);mesh.castShadow=true;mesh.receiveShadow=true;parent.add(mesh);return mesh;
}
function addPorcelainMedallion(parent,radius,y,texture){
 const mat=porcelainGlaze('#ffffff',.22,texture);const disk=new THREE.Mesh(new THREE.CircleGeometry(radius,64),mat);disk.rotation.x=-Math.PI/2;disk.position.y=y;disk.receiveShadow=true;parent.add(disk);return disk;
}
function buildPorcelainVessel(type){
 const template=bundledPorcelainTemplates.get(type.id);
 if(!template)throw new Error('The bundled porcelain model is missing: '+(type.title||type.id));
 const root=template.clone(true);
 root.name='ImportedPorcelain_'+type.id;
 root.userData.porcelainTitle=type.title;
 // Imported museum vessels use a smooth glazed-ceramic finish rather than the
 // fine-grain bump treatment used by the excavation environment.
 root.traverse(node=>{
  if(!node.isMesh)return;
  node.castShadow=true;node.receiveShadow=true;
  node.userData.smoothPorcelain=true;
  const materials=Array.isArray(node.material)?node.material:[node.material];
  for(const material of materials){
   if(!material)continue;
   material.roughness=.19;
   material.metalness=0;
   material.bumpMap=null;
   material.bumpScale=0;
   material.normalMap=null;
   if('clearcoat' in material){material.clearcoat=.42;material.clearcoatRoughness=.12;}
   if('envMapIntensity' in material)material.envMapIntensity=1.15;
   material.needsUpdate=true;
  }
 });
 return root;
}
// Museum Gallery bridge: this lives inside the gameplay closure and therefore
// can access the real Level 01 model templates, the bundled gzip assets and the
// same GLTF/Draco loader used by excavation and Level 03.
const suisuiMuseumPendingModels=new Map();
window.__suisuiMuseumGetLevelModel=async function(kind){
 const id=(kind==='censer'||kind==='chenghuaTripod')?'chenghuaTripod':kind;
 const type=PORCELAIN_TYPES.find(item=>item.id===id);
 if(!type)throw new Error('Unknown Level 01 museum model: '+kind);
 if(bundledPorcelainTemplates.has(id))return buildPorcelainVessel(type);
 if(!loader||typeof loader.parse!=='function')throw new Error('Game GLB loader not ready; try again shortly.');
 if(!suisuiMuseumPendingModels.has(id)){
  const pending=(async()=>{
   const encoded=type.bundleKey==='level3YongleCenser'
     ? LEVEL3_OFFERING_GLB_GZIP_BASE64.censer
     : BUNDLED_PORCELAIN_GLB_GZIP_BASE64[type.bundleKey];
   if(!encoded)throw new Error('Missing original GLB for '+type.title);
   const bytes=await decodeBundledGzipBase64(encoded,type.title);
   return await new Promise((resolve,reject)=>{
    try{loader.parse(bytes,'',gltf=>{
     try{if(!gltf?.scene)throw Error('Empty GLB: '+type.title);
      const template=normalisePorcelainModel(gltf.scene);
      template.name='Museum_'+id;
      resolve(template);
     }catch(e){reject(e);}
    },reject);}catch(e){reject(e);}
   });
  })();
  suisuiMuseumPendingModels.set(id,pending);
  pending.catch(()=>suisuiMuseumPendingModels.delete(id));
 }
 const template=await suisuiMuseumPendingModels.get(id);
 // Return a separate Object3D to avoid moving the real playable model.
 const copy=template.clone(true);
 copy.name='Museum_'+id;
 return copy;
};

// Five supplied museum finds: imported directly from the user's GLB assets.
const LEVEL3_OFFERING_GLB_GZIP_BASE64={
 jade:'assets/models/jade.glb',
 meat:'assets/models/meat.glb',
 grain:'assets/models/grain.glb',
 silk:'assets/models/silk.glb',
 cup:'assets/models/cup.glb',
 censer:'assets/models/censer.glb',
};
const PORCELAIN_TYPES=[
 {id:'chenghuaTripod',bundleKey:'level3YongleCenser',title:'Ming Yongle Blue-and-White Two-Handled Tripod Censer with Sea-and-Cliff Motif',baseScale:.88,scaleY:1},
 {id:'zhengdeBowl',bundleKey:'zhengdeBowl',title:'Ming Zhengde Blue-and-White Scrolling Bao-Xiang Flower Wide-Mouthed Bowl',baseScale:.82,scaleY:1},
 {id:'xuandePeacockCup',bundleKey:'xuandePeacockCup',title:'Ming Xuande Peacock-Green-Glazed Target Cup',baseScale:.82,scaleY:1},
 {id:'chenghuaGreenBox',bundleKey:'chenghuaGreenBox',title:'Ming Chenghua White-Glazed Green-Painted Scroll-and-Lingzhi Covered Box',baseScale:.82,scaleY:1},
 {id:'yongleWaterdrop',bundleKey:'yongleWaterdrop',title:'Ming Yongle White-Glazed Water Dropper',baseScale:.82,scaleY:1}
];
function assignPorcelainBurialLocations(){
 const shuffled=shuffleArray(soilColumns.filter(c=>c.interactive));
 const selected=[];
 const pool=shuffled.filter(c=>Math.hypot(c.x-DUCK_X,c.z-DUCK_Z)>2.25);
 for(const col of pool){
  if(selected.every(other=>Math.hypot(other.x-col.x,other.z-col.z)>1.85)){selected.push(col);if(selected.length===PORCELAIN_ARTIFACT_COUNT)break;}
 }
 if(selected.length<PORCELAIN_ARTIFACT_COUNT){
  for(const col of shuffled){if(selected.includes(col))continue;if(selected.every(other=>Math.hypot(other.x-col.x,other.z-col.z)>1.15)){selected.push(col);if(selected.length===PORCELAIN_ARTIFACT_COUNT)break;}}
 }
 const depthPool=shuffleArray([1,2,2,3,4]);
 porcelainArtifacts.forEach((artifact,i)=>{
  const col=selected[i]||shuffled[i];if(!col)return;
  const depth=depthPool[i]||1;
  artifact.column=col;artifact.coverDepth=depth;artifact.x=col.x+(Math.random()-.5)*.10;artifact.z=col.z+(Math.random()-.5)*.10;
  artifact.covered=true;artifact.collected=false;artifact.collecting=false;artifact.revealStart=0;artifact.collectionStart=0;
  artifact.mesh.position.set(artifact.x,SURFACE_Y-depth*SOIL_LAYER_STEP-.035,artifact.z);
  artifact.mesh.rotation.set((Math.random()-.5)*.08,Math.random()*Math.PI*2,(Math.random()-.5)*.08);
  artifact.mesh.scale.set(artifact.baseScale,artifact.baseScale*artifact.scaleY,artifact.baseScale);artifact.mesh.visible=false;
 });
}
function makePorcelainArtifacts(){
 porcelainArtifacts.length=0;
 for(const type of PORCELAIN_TYPES){
  const mesh=buildPorcelainVessel(type),baseScale=type.baseScale||.82;mesh.scale.set(baseScale,baseScale*(type.scaleY||1),baseScale);mesh.visible=false;scene.add(mesh);
  porcelainArtifacts.push({id:type.id,title:type.title,type,mesh,baseScale,scaleY:type.scaleY||1,covered:true,collected:false,collecting:false,column:null,coverDepth:1,x:0,z:0,revealStart:0,collectionStart:0});
 }
 assignPorcelainBurialLocations();
}
function resetPorcelainArtifacts(){
 collectedCount=0;
 assignPorcelainBurialLocations();
}

function createPatch(x,z){
 const now=performance.now();if(now-lastPatchAt<145)return;if(lastPatchPoint&&Math.hypot(x-lastPatchPoint.x,z-lastPatchPoint.z)<.46)return;lastPatchAt=now;lastPatchPoint={x,z};
 const depth=getDepthAt(x,z),r=.22+Math.random()*.08;const mat=new THREE.MeshBasicMaterial({color:'#1d130d',transparent:true,opacity:.18,depthWrite:false,side:THREE.DoubleSide});const disk=new THREE.Mesh(patchGeometry,mat);disk.rotation.x=-Math.PI/2;disk.position.set(x,SURFACE_Y-depth*SOIL_LAYER_STEP+.008,z);disk.scale.set(r,r*.74,1);disk.renderOrder=2;scene.add(disk);patches.push({disk,life:.8});if(patches.length>18){const p=patches.shift();scene.remove(p.disk);p.disk.material.dispose()}
}
function spawnDust(x,z,dx,dz){const now=performance.now();if(now-lastDust<145)return;lastDust=now;for(let i=0;i<2;i++){const m=new THREE.Mesh(dustGeometry,new THREE.MeshBasicMaterial({color:['#c39a68','#8c6542'][i%2],transparent:true,opacity:.42}));const size=.022+Math.random()*.018;m.scale.setScalar(size);m.position.set(x+(Math.random()-.5)*.22,SURFACE_Y-getDepthAt(x,z)*SOIL_LAYER_STEP+.035+Math.random()*.035,z+(Math.random()-.5)*.22);scene.add(m);dust.push({mesh:m,velocity:new THREE.Vector3((Math.random()-.5)*.55-dx*1.5,.24+Math.random()*.38,(Math.random()-.5)*.55-dz*1.5),life:.22+Math.random()*.18})}}
function addDynamic(mesh,velocity,angular,radius,floorY,kind,mass=.2){const d={mesh,velocity:velocity.clone(),angular:angular.clone(),radius,floorY,kind,mass,life:kind==='soil'?2.2+Math.random()*.7:3.1+Math.random()*.9,restitution:kind==='soil'?.025:.045,friction:kind==='soil'?.18:.28};debris.push(d);if(debris.length>110){const old=debris.shift();scene.remove(old.mesh);old.mesh.visible=false}return d;}
function launchSoil(c,x,z,dx,dz){
 if(c.removed||!c.active)return;
 c.removed=true;c.active=false;removedCount++;if(c.nearDuck)nearDuckRemoved++;
 c.column.depth=Math.min(SOIL_LAYER_COUNT,c.column.depth+1);writeSoilInstance(c,false);writeTerrainColumn(c.column);
 const next=c.column.layers[c.layer+1];if(next&&c.column.interactive){next.active=true;writeSoilInstance(next,true)}
 const away=new THREE.Vector3(c.mesh?c.mesh.position.x-x:c.home.x-x,0,c.mesh?c.mesh.position.z-z:c.home.z-z);
 if(away.length()<.05)away.set(Math.random()-.5,0,Math.random()-.5);away.normalize();
 const move=new THREE.Vector3(dx,0,dz);if(move.length()>.001)move.normalize();
 // The shovel pushes clods sideways/forward; vertical lift and spin are deliberately small.
 away.multiplyScalar(.42).addScaledVector(move,.82);if(away.length()<.01)away.set(Math.random()-.5,0,Math.random()-.5);away.normalize();
 const shove=.42+Math.random()*.26+(move.length()>.001?.20:0);
 const v=new THREE.Vector3(away.x*shove,.045+Math.random()*.075,away.z*shove);
 const a=new THREE.Vector3((Math.random()-.5)*.95,(Math.random()-.5)*.7,(Math.random()-.5)*.95);
 const mesh=new THREE.Mesh(c.geometry,getSoilDebrisMaterial(c.color));mesh.position.copy(c.home);mesh.rotation.copy(c.homeRot);mesh.scale.copy(c.homeScale);mesh.castShadow=true;mesh.receiveShadow=true;scene.add(mesh);
 const floorY=Math.max(PIT_BOTTOM_Y+.05,c.home.y-SOIL_LAYER_STEP+.13);
 const d=addDynamic(mesh,v,a,.16+Math.random()*.055,floorY,'soil',.85+Math.random()*.4);d.life=2.2+Math.random()*.7;d.restitution=.025;d.friction=.18;
}
function exposeShard(s,x,z,dx,dz){
 if(s.covered)return;s.physicsActive=true;activePhysicsShards.add(s);
 const d=Math.hypot(s.mesh.position.x-x,s.mesh.position.z-z),fall=Math.max(.10,1-d/(DIG_RADIUS+s.radius));
 const away=new THREE.Vector3(s.mesh.position.x-x,0,s.mesh.position.z-z);if(away.length()<.02)away.set(Math.random()-.5,0,Math.random()-.5);away.normalize();
 const mv=new THREE.Vector3(dx,0,dz);if(mv.length()>.001)mv.normalize();
 const push= s.surface ? .32 : .23;
 s.velocity.x+=(away.x*push+mv.x*push*1.05)*fall;s.velocity.z+=(away.z*push+mv.z*push*1.05)*fall;
 s.velocity.y=Math.min(.12,s.velocity.y+.012*fall);
 s.angular.y=Math.max(-1.25,Math.min(1.25,s.angular.y+(Math.random()-.5)*.35*fall));
 s.angular.x=Math.max(-.45,Math.min(.45,s.angular.x+(Math.random()-.5)*.18*fall));
 s.angular.z=Math.max(-.45,Math.min(.45,s.angular.z+(Math.random()-.5)*.18*fall));
 const h=Math.hypot(s.velocity.x,s.velocity.z);if(h>.82){s.velocity.x*=.82/h;s.velocity.z*=.82/h;}
 if(!s.moved){s.moved=true;nudgedCount++;if(s.surface&&s.column){s.column.surfaceSoilRevealed=true;const top=s.column.layers[0];if(top&&!top.removed){top.active=true;writeSoilInstance(top,true)}}}
}
function nearbyShards(x,z,radius=DIG_RADIUS+.5){
 const center=getColumnAt(x,z);if(!center)return[];const range=Math.ceil(radius/SOIL_SPACING)+1,out=[];
 for(let ix=Math.max(0,center.ix-range);ix<=Math.min(soilNX-1,center.ix+range);ix++)for(let iz=Math.max(0,center.iz-range);iz<=Math.min(soilNZ-1,center.iz+range);iz++){const col=soilGrid[ix]?.[iz];if(!col||!col.shards)continue;for(const sh of col.shards){if(Math.hypot(sh.homeX-x,sh.homeZ-z)<=radius+sh.radius)out.push(sh)}}
 return out;
}
function updateShardExposure(x,z){
 for(const s of nearbyShards(x,z,DIG_RADIUS+.55)){
  if(!s.covered||s.surface||s.collected||s.collecting)continue;
  const depth=s.column?.depth||0;
  if(depth>=s.coverDepth){
   s.covered=false;s.revealedAt=performance.now();s.mesh.visible=true;
   const restY=getShardRestY(s,s.homeX,s.homeZ);s.mesh.position.set(s.homeX,restY,s.homeZ);s.floorY=restY;
   s.velocity.set(0,0,0);s.angular.set(0,0,0);s.physicsActive=false;activePhysicsShards.delete(s);syncShardInstance(s);
  }
 }
}
function duckDisplayTargetPosition(){const lift=duckTemplate?(.7*(duckTemplate.userData.normalizedHeight||1)):.02;return new THREE.Vector3(duckDisplay.x,duckDisplay.standTop+lift,duckDisplay.z)}
function duckCleaningTargetPosition(){
 const h=duckTemplate?.userData?.normalizedHeight||1;
 // The bundled GLB is normalised around its own bounding-box centre. Keeping its
 // origin on the screen's centre line centres the whole artifact in the close-up.
 return new THREE.Vector3(0,SURFACE_Y+.70*h,0);
}
function startDuckCleaningCameraTween(now,destination){
 if(!camera)return;
 if(!duckCleaningCameraHome)duckCleaningCameraHome={position:camera.position.clone(),quaternion:camera.quaternion.clone(),fov:camera.fov};
 let targetPosition,targetQuaternion,targetFov;
 if(destination==='close'){
  targetPosition=new THREE.Vector3(0,SURFACE_Y+1.72,4.05);
  const focus=duckCleaningTargetPosition();
  const helper=new THREE.PerspectiveCamera(35,camera.aspect,camera.near,camera.far);helper.position.copy(targetPosition);helper.lookAt(focus);
  targetQuaternion=helper.quaternion.clone();targetFov=35;
 }else{
  targetPosition=duckCleaningCameraHome.position.clone();
  targetQuaternion=duckCleaningCameraHome.quaternion.clone();
  targetFov=duckCleaningCameraHome.fov;
 }
 duckCleaningCameraTween={start:now,duration:1700,fromPosition:camera.position.clone(),toPosition:targetPosition,fromQuaternion:camera.quaternion.clone(),toQuaternion:targetQuaternion,fromFov:camera.fov,toFov:targetFov};
}
function disposeDuckCleaningSurfaceFilm(){
 // Remove only the lightweight overlay meshes/materials; original duck geometry and materials stay untouched.
 for(const layer of duckCleaningOverlays){
  if(layer.overlay&&layer.overlay.parent)layer.overlay.parent.remove(layer.overlay);
  if(layer.texture)layer.texture.dispose();
  if(layer.colorTexture)layer.colorTexture.dispose();
  if(layer.overlayMaterial)layer.overlayMaterial.dispose();
 }
 duckCleaningOverlays=[];duckCleaningOverlayByMesh.clear();duckCleaningOriginalMeshes=[];
 duckCleaningInitialAlpha=0;duckCleaningLastProgressAt=0;duckCleaningProgressCells=0;duckCleaningProgressTarget=1;duckCleaningTotalSpots=0;duckCleaningRemovedSpots=0;
 duckCleaningLastUVPoint=null;duckCleaningLastUVMesh=null;duckCleaningLastWorldPoint=null;
 duckCleaningFrontMeshes=[];duckCleaningFrontUVByMesh.clear();
}
function buildDuckCleaningSurfaceCells(mesh,grid=128,viewDirection=null){
 // Rasterise the actual UV triangles, not just their vertices. This prevents
 // unpainted holes between sampled vertices (which previously made some areas
 // impossible to clean). A modest per-mesh cap keeps the one-time setup responsive.
 const geometry=mesh?.geometry,uv=geometry?.attributes?.uv,position=geometry?.attributes?.position;
 if(!uv||!position||!uv.count)return new Set();
 const normal=geometry.attributes.normal,index=geometry.index;
 const normalMatrix=normal?new THREE.Matrix3().getNormalMatrix(mesh.matrixWorld):null;
 const ne=normalMatrix?.elements;
 const total=index?index.count:position.count;
 const drawStart=Math.max(0,Math.floor(geometry.drawRange?.start||0));
 const rawCount=geometry.drawRange&&Number.isFinite(geometry.drawRange.count)?geometry.drawRange.count:Math.max(0,total-drawStart);
 const drawCount=Math.max(0,Math.min(rawCount,total-drawStart));
 const triangleCount=Math.floor(drawCount/3);
 if(!triangleCount)return new Set();
 const stride=Math.max(1,Math.ceil(triangleCount/50000));
 const occupied=new Set();
 const getIndex=(i)=>index?index.getX(i):i;
 const readUV=(i)=>[uv.getX(i),uv.getY(i)];
 const readPos=(i)=>[position.getX(i),position.getY(i),position.getZ(i)];
 const readNormal=(i)=>normal?[normal.getX(i),normal.getY(i),normal.getZ(i)]:null;
 const vdir=viewDirection||new THREE.Vector3(0,0,1);
 for(let tri=0;tri<triangleCount;tri+=stride){
  const base=drawStart+tri*3,ia=getIndex(base),ib=getIndex(base+1),ic=getIndex(base+2);
  if(ia>=uv.count||ib>=uv.count||ic>=uv.count||ia>=position.count||ib>=position.count||ic>=position.count)continue;
  const ua=readUV(ia),ub=readUV(ib),uc=readUV(ic);
  if(!ua.every(Number.isFinite)||!ub.every(Number.isFinite)||!uc.every(Number.isFinite))continue;
  // A triangle crossing the atlas seam should not paint a huge rectangle over
  // the whole texture. Its neighbouring triangles still define the visible island.
  const minU=Math.min(ua[0],ub[0],uc[0]),maxU=Math.max(ua[0],ub[0],uc[0]);
  const minV=Math.min(ua[1],ub[1],uc[1]),maxV=Math.max(ua[1],ub[1],uc[1]);
  if(maxU-minU>.55||maxV-minV>.55)continue;
  let nx=0,ny=0,nz=0;
  if(normal){
   const na=readNormal(ia),nb=readNormal(ib),nc=readNormal(ic);
   nx=na[0]+nb[0]+nc[0];ny=na[1]+nb[1]+nc[1];nz=na[2]+nb[2]+nc[2];
  }else{
   const pa=readPos(ia),pb=readPos(ib),pc=readPos(ic);
   const abx=pb[0]-pa[0],aby=pb[1]-pa[1],abz=pb[2]-pa[2];
   const acx=pc[0]-pa[0],acy=pc[1]-pa[1],acz=pc[2]-pa[2];
   nx=aby*acz-abz*acy;ny=abz*acx-abx*acz;nz=abx*acy-aby*acx;
  }
  if(ne){
   const wx=ne[0]*nx+ne[3]*ny+ne[6]*nz;
   const wy=ne[1]*nx+ne[4]*ny+ne[7]*nz;
   const wz=ne[2]*nx+ne[5]*ny+ne[8]*nz;
   const nl=Math.hypot(wx,wy,wz)||1;
   // Exclude rear-facing and nearly edge-on triangles; these cannot be brushed
   // reliably from the close-up camera and should not block completion.
   if(wx*vdir.x+wy*vdir.y+wz*vdir.z<nl*.045)continue;
  }
  const ax=ua[0]*grid,ay=(1-ua[1])*grid;
  const bx=ub[0]*grid,by=(1-ub[1])*grid;
  const cx=uc[0]*grid,cy=(1-uc[1])*grid;
  const denom=(by-cy)*(ax-cx)+(cx-bx)*(ay-cy);
  if(Math.abs(denom)<.0001){
   const px=Math.max(0,Math.min(grid-1,Math.floor((ax+bx+cx)/3)));
   const py=Math.max(0,Math.min(grid-1,Math.floor((ay+by+cy)/3)));
   occupied.add(py*grid+px);continue;
  }
  const x0=Math.max(0,Math.floor(Math.min(ax,bx,cx)-.5));
  const x1=Math.min(grid-1,Math.ceil(Math.max(ax,bx,cx)-.5));
  const y0=Math.max(0,Math.floor(Math.min(ay,by,cy)-.5));
  const y1=Math.min(grid-1,Math.ceil(Math.max(ay,by,cy)-.5));
  for(let y=y0;y<=y1;y++)for(let x=x0;x<=x1;x++){
   const px=x+.5,py=y+.5;
   const wa=((by-cy)*(px-cx)+(cx-bx)*(py-cy))/denom;
   const wb=((cy-ay)*(px-cx)+(ax-cx)*(py-cy))/denom;
   const wc=1-wa-wb;
   if(wa>=-.015&&wb>=-.015&&wc>=-.015)occupied.add(y*grid+x);
  }
 }
 // Close tiny raster gaps so the visible film and the hit-test mask stay continuous.
 const expanded=new Set(occupied);
 for(const key of occupied){
  const x=key%grid,y=Math.floor(key/grid);
  for(let oy=-1;oy<=1;oy++)for(let ox=-1;ox<=1;ox++){
   const xx=x+ox,yy=y+oy;if(xx>=0&&xx<grid&&yy>=0&&yy<grid)expanded.add(yy*grid+xx);
  }
 }
 return expanded;
}
function duckCleaningUVCell(uv){
 if(!uv||!Number.isFinite(uv.x)||!Number.isFinite(uv.y))return null;
 const u=Math.max(0,Math.min(1,uv.x)),v=Math.max(0,Math.min(1,uv.y));
 const x=Math.max(0,Math.min(DUCK_CLEANING_UV_GRID-1,Math.floor(u*DUCK_CLEANING_UV_GRID)));
 const y=Math.max(0,Math.min(DUCK_CLEANING_UV_GRID-1,Math.floor((1-v)*DUCK_CLEANING_UV_GRID)));
 return {x,y,key:y*DUCK_CLEANING_UV_GRID+x};
}
function isDuckCleaningFrontUV(mesh,uv){
 if(!uv)return false;
 const cells=duckCleaningFrontUVByMesh.get(mesh?.uuid);
 if(!cells)return duckCleaningFrontUVByMesh.size===0;
 const cell=duckCleaningUVCell(uv);if(!cell)return false;
 // A one-texel tolerance avoids false gaps along UV triangle boundaries.
 for(let oy=-1;oy<=1;oy++)for(let ox=-1;ox<=1;ox++){
  const x=cell.x+ox,y=cell.y+oy;
  if(x>=0&&x<DUCK_CLEANING_UV_GRID&&y>=0&&y<DUCK_CLEANING_UV_GRID&&cells.has(y*DUCK_CLEANING_UV_GRID+x))return true;
 }
 return false;
}
function duckCleaningUVDelta(a,b){
 let du=b.x-a.x,dv=b.y-a.y;
 if(du>.5)du-=1;else if(du<-.5)du+=1;
 if(dv>.5)dv-=1;else if(dv<-.5)dv+=1;
 return {x:du,y:dv,distance:Math.hypot(du,dv)};
}
function duckCleaningUVScaleAtHit(hit){
 const mesh=hit?.object,geometry=mesh?.geometry,uv=geometry?.attributes?.uv,pos=geometry?.attributes?.position;
 if(!mesh||!uv||!pos||!Number.isFinite(hit.faceIndex))return .55;
 const start=Math.max(0,Math.floor(geometry.drawRange?.start||0))+hit.faceIndex*3;
 const index=geometry.index;
 const ids=[0,1,2].map(k=>index?index.getX(start+k):start+k);
 if(ids.some(i=>i<0||i>=uv.count||i>=pos.count))return .55;
 const points=ids.map(i=>new THREE.Vector3(pos.getX(i),pos.getY(i),pos.getZ(i)).applyMatrix4(mesh.matrixWorld));
 const tex=ids.map(i=>new THREE.Vector2(uv.getX(i),uv.getY(i)));
 let uvSq=0,worldSq=0;
 for(const [a,b] of [[0,1],[1,2],[2,0]]){
  let du=tex[b].x-tex[a].x,dv=tex[b].y-tex[a].y;
  if(du>.5)du-=1;else if(du<-.5)du+=1;
  if(dv>.5)dv-=1;else if(dv<-.5)dv+=1;
  uvSq+=du*du+dv*dv;worldSq+=points[a].distanceToSquared(points[b]);
 }
 return worldSq>1e-10?Math.sqrt(uvSq/worldSq):.55;
}
function duckCleaningBrushRadiusUV(hit){
 const scale=duckCleaningUVScaleAtHit(hit);
 // Approximate the soft brush head footprint in UV space from the hit triangle's
 // actual world-to-UV scale, so the active radius follows the model's front UV.
 return Math.max(.008,Math.min(.10,.060*scale));
}
async function createDuckCleaningDirt(){
 if(!duck||!THREE||duckCleaningDirtBuilding)return;
 const buildToken=++duckCleaningDirtBuildToken;duckCleaningDirtBuilding=true;duckCleaningDirtBuildFailed=false;
 // Build the cleaning target from the duck's camera-facing UV islands. The brush
 // is only active where a ray lands on this front-side UV surface.
 if(duckDirtGroup&&duckDirtGroup.parent){
  duckDirtGroup.parent.remove(duckDirtGroup);
  const oldResources=new Set();
  duckDirtGroup.traverse(o=>{if(o.isMesh){if(o.geometry)oldResources.add(o.geometry);const ms=Array.isArray(o.material)?o.material:[o.material];ms.forEach(m=>{if(m)oldResources.add(m)})}});
  oldResources.forEach(r=>r.dispose());
 }
 duckDirtGroup=new THREE.Group();duckDirtGroup.name='ThreeJSDuckVisibleSurfaceSoilClods';duck.add(duckDirtGroup);duckDirtMeshes=[];duckCleaningClodMarkers=[];
 disposeDuckCleaningSurfaceFilm();
 const originalDuckPosition=duck.position.clone();
 let lastLiveDuckPosition=originalDuckPosition.clone();
 const futureDuckPosition=duckCleaningTargetPosition();
 // Sample in the exact close-up pose. Each selected point is a real Raycaster hit
 // on the frontmost visible triangle, so the clods cannot be placed behind the duck.
 duck.position.copy(futureDuckPosition);duck.updateMatrixWorld(true);duckDirtGroup.updateMatrixWorld(true);
 const cameraPosition=new THREE.Vector3(0,SURFACE_Y+1.72,4.05);
 const aspect=Math.max(.5,Math.min(3,(viewport?.clientWidth||window.innerWidth)/(viewport?.clientHeight||window.innerHeight)));
 const sampleCamera=new THREE.PerspectiveCamera(35,aspect,.05,100);
 sampleCamera.position.copy(cameraPosition);sampleCamera.lookAt(futureDuckPosition);sampleCamera.updateProjectionMatrix();sampleCamera.updateMatrixWorld(true);
 const bounds=new THREE.Box3().setFromObject(duck),boundsSize=bounds.getSize(new THREE.Vector3());
 const modelSpan=Math.max(boundsSize.x,boundsSize.y,boundsSize.z,.1);
 const inverseDuckWorld=new THREE.Matrix4().copy(duck.matrixWorld).invert();
 const modelMeshes=[];
 duck.traverse(obj=>{
  if(!obj.isMesh||!obj.geometry?.attributes?.position)return;
  let parent=obj,insideDirt=false;while(parent){if(parent===duckDirtGroup){insideDirt=true;break;}parent=parent.parent;}
  if(!insideDirt)modelMeshes.push(obj);
 });
 const fail=(message)=>{
  duck.position.copy(lastLiveDuckPosition);duck.updateMatrixWorld(true);
  const statusEl=$('cleanStatus');if(statusEl)statusEl.textContent=message;
  duckCleaningTotalSpots=0;duckCleaningRemovedSpots=0;duckCleaningDirtBuilding=false;duckCleaningDirtBuildFailed=true;
 };
 if(!modelMeshes.length){fail('Duck surface unavailable. Clods could not be placed.');return;}
 duck.updateMatrixWorld(true);
 duckCleaningFrontUVByMesh.clear();
 // Use the real 3D duck meshes directly. Front-facing normals, not UV islands,
 // determine where clods can be placed and where the brush can make contact.
 duckCleaningFrontMeshes=modelMeshes.slice();

 // Project the model bounds into the cleaning camera to sample only its visible silhouette.
 const corners=[];
 for(const x of [bounds.min.x,bounds.max.x])for(const y of [bounds.min.y,bounds.max.y])for(const z of [bounds.min.z,bounds.max.z])corners.push(new THREE.Vector3(x,y,z).project(sampleCamera));
 let minX=1,maxX=-1,minY=1,maxY=-1;
 for(const q of corners){minX=Math.min(minX,q.x);maxX=Math.max(maxX,q.x);minY=Math.min(minY,q.y);maxY=Math.max(maxY,q.y);}
 minX=Math.max(-.94,minX-.025);maxX=Math.min(.94,maxX+.025);
 minY=Math.max(-.94,minY-.025);maxY=Math.min(.94,maxY+.025);
 const ray=new THREE.Raycaster(),surfaceHits=[];
 const columns=9,rows=7;
 // Restore the excavation pose and let the discovery frame render before any surface sampling.
 duck.position.copy(originalDuckPosition);duck.updateMatrixWorld(true);
 await new Promise(resolve=>requestAnimationFrame(resolve));
 if(buildToken!==duckCleaningDirtBuildToken||!duck||!duck.parent)return;
 for(let row=0;row<rows;row++){
  const livePosition=duck.position.clone();lastLiveDuckPosition.copy(livePosition);
  duck.position.copy(futureDuckPosition);duck.updateMatrixWorld(true);
  for(let col=0;col<columns;col++){
   const u=col/(columns-1),v=row/(rows-1);
   const ndc=new THREE.Vector2(minX+(maxX-minX)*u,maxY-(maxY-minY)*v);
   ray.setFromCamera(ndc,sampleCamera);
   const hit=ray.intersectObjects(duckCleaningFrontMeshes,false)[0];
   if(!hit||!hit.face||!hit.object?.geometry)continue;
   const mesh=hit.object;mesh.updateWorldMatrix(true,false);
   const normalMatrix=new THREE.Matrix3().getNormalMatrix(mesh.matrixWorld);
   const localNormal=hit.face.normal.clone().normalize();
   const worldNormal=localNormal.clone().applyMatrix3(normalMatrix).normalize();
   const towardCamera=sampleCamera.position.clone().sub(hit.point).normalize();
   if(worldNormal.dot(towardCamera)<.02)continue;
   const localPoint=mesh.worldToLocal(hit.point.clone());
   const sx=new THREE.Vector3().setFromMatrixColumn(mesh.matrixWorld,0).length();
   const sy=new THREE.Vector3().setFromMatrixColumn(mesh.matrixWorld,1).length();
   const sz=new THREE.Vector3().setFromMatrixColumn(mesh.matrixWorld,2).length();
   const worldScale=Math.max(1e-7,(sx+sy+sz)/3);
   surfaceHits.push({mesh,localPoint,localNormal,worldPoint:hit.point.clone(),worldScale,faceIndex:hit.faceIndex??-1,uv:hit.uv?hit.uv.clone():null,uvScale:duckCleaningUVScaleAtHit(hit)});
  }
  duck.position.copy(livePosition);duck.updateMatrixWorld(true);
  if(row<rows-1){
   await new Promise(resolve=>requestAnimationFrame(resolve));
   if(buildToken!==duckCleaningDirtBuildToken||!duck||!duck.parent)return;
  }
 }
 if(!surfaceHits.length){fail('Duck surface not detected. Adjust the view.');return;}
 const finalLiveDuckPosition=duck.position.clone();lastLiveDuckPosition.copy(finalLiveDuckPosition);
 duck.position.copy(futureDuckPosition);duck.updateMatrixWorld(true);
 // Select six well-spaced points across the visible front, not six random UV islands.
 const selected=[];
 const minSpacing=Math.max(.045,modelSpan*.052);
 let pool=surfaceHits.slice();
 // Start near the centre of the visible duck, then distribute the remaining clods over the silhouette.
 const screenCentre=new THREE.Vector3(0,0,0);
 const projected=pool.map(p=>({p,ndc:p.worldPoint.clone().project(sampleCamera)}));
 projected.sort((a,b)=>a.ndc.x*a.ndc.x+a.ndc.y*a.ndc.y-(b.ndc.x*b.ndc.x+b.ndc.y*b.ndc.y));
 if(projected.length)selected.push(projected[0].p);
 while(selected.length<DUCK_CLEANING_TARGET_CLODS&&pool.length){
  let bestIndex=-1,bestDistance=-1;
  for(let i=0;i<pool.length;i++){
   const candidate=pool[i];
   if(selected.includes(candidate))continue;
   let nearest=Infinity;
   for(const chosen of selected)nearest=Math.min(nearest,candidate.worldPoint.distanceTo(chosen.worldPoint));
   if(nearest>bestDistance){bestDistance=nearest;bestIndex=i;}
  }
  if(bestIndex<0)break;
  const threshold=selected.length<DUCK_CLEANING_TARGET_CLODS-1?minSpacing*.45:minSpacing*.24;
  if(bestDistance<threshold&&selected.length>=DUCK_CLEANING_TARGET_CLODS-1)break;
  selected.push(pool[bestIndex]);
 }
 // Always fill to exactly six, using additional real front-facing surface hits
 // when the spacing pass reaches a narrow part of the duck silhouette.
 if(selected.length<DUCK_CLEANING_TARGET_CLODS){
  for(const candidate of pool){
   if(selected.length>=DUCK_CLEANING_TARGET_CLODS)break;
   if(selected.includes(candidate))continue;
   selected.push(candidate);
  }
 }
 const palette=[
  {main:'#57301b',light:'#7b4a28',dark:'#382116',ash:'#604a37'},
  {main:'#633a22',light:'#895633',dark:'#402516',ash:'#71563e'},
  {main:'#4c3020',light:'#70482f',dark:'#302015',ash:'#634f3e'},
  {main:'#6b4025',light:'#8f5b35',dark:'#452817',ash:'#76583f'},
  {main:'#553a26',light:'#795638',dark:'#372518',ash:'#6c5844'}
 ];
 function makeIrregularSurfaceClodGeometry(seed=0){
  const geo=new THREE.IcosahedronGeometry(1,0),a=geo.attributes.position;
  let state=(seed+1)*2654435761>>>0;
  const rand=()=>{state=(state*1664525+1013904223)>>>0;return state/4294967296;};
  for(let i=0;i<a.count;i++){
   const f=.60+rand()*.76;
   a.setXYZ(i,a.getX(i)*f,a.getY(i)*(.62+rand()*.46),a.getZ(i)*(.64+rand()*.60));
  }
  a.needsUpdate=true;geo.computeVertexNormals();return geo;
 }
 const carrierMap=new Map();
 const carrierFor=mesh=>{
  let carrier=carrierMap.get(mesh.uuid);if(carrier)return carrier;
  const relative=inverseDuckWorld.clone().multiply(mesh.matrixWorld);
  carrier=new THREE.Group();carrier.name='VisibleSurfaceAttachment_'+(mesh.name||mesh.uuid.slice(0,8));
  carrier.matrixAutoUpdate=false;carrier.matrix.copy(relative);carrier.matrixWorldNeedsUpdate=true;
  duckDirtGroup.add(carrier);carrierMap.set(mesh.uuid,carrier);return carrier;
 };
 let id=0;
 for(const point of selected){
  const color=palette[Math.floor(Math.random()*palette.length)];
  const radiusWorld=.026+Math.random()*.0075,localRadius=radiusWorld/point.worldScale;
  const localOffset=(.0012+radiusWorld*.18)/point.worldScale;
  const cluster=new THREE.Group();cluster.name=`Visible_Surface_Soil_Clod_${++id}`;
  cluster.position.copy(point.localPoint).addScaledVector(point.localNormal,localOffset);
  cluster.quaternion.setFromUnitVectors(new THREE.Vector3(0,1,0),point.localNormal);
  cluster.rotateY(Math.random()*Math.PI*2);
  cluster.userData.dirtSpot={id,removed:false};
  cluster.userData.surfaceAnchor={meshUUID:point.mesh.uuid,meshName:point.mesh.name||'',faceIndex:point.faceIndex,uv:point.uv?{x:point.uv.x,y:point.uv.y}:null,uvRadius:Math.max(.009,Math.min(.09,localRadius*point.worldScale*(point.uvScale||.55)*2.7)),attachment:'visible front 3D surface hit'};
  const stainMat=new THREE.MeshStandardMaterial({color:color.dark,roughness:1,transparent:true,opacity:.68,depthWrite:false,side:THREE.DoubleSide,polygonOffset:true,polygonOffsetFactor:-2,polygonOffsetUnits:-2});
  const earthMat=new THREE.MeshStandardMaterial({color:color.main,roughness:.99,flatShading:true,side:THREE.DoubleSide,polygonOffset:true,polygonOffsetFactor:-2,polygonOffsetUnits:-2});
  const grainMat=new THREE.MeshStandardMaterial({color:color.light,roughness:1,flatShading:true,side:THREE.DoubleSide,polygonOffset:true,polygonOffsetFactor:-2,polygonOffsetUnits:-2});
  const ashMat=new THREE.MeshStandardMaterial({color:color.ash,roughness:1,flatShading:true,side:THREE.DoubleSide,polygonOffset:true,polygonOffsetFactor:-2,polygonOffsetUnits:-2});
  const stain=new THREE.Mesh(new THREE.SphereGeometry(1,8,6),stainMat);
  stain.scale.set(localRadius*1.5,localRadius*.15,localRadius*1.08);stain.position.y=localRadius*.06;stain.renderOrder=48;cluster.add(stain);
  const earth=new THREE.Mesh(makeIrregularSurfaceClodGeometry(id),earthMat);
  earth.scale.set(localRadius,localRadius*.40,localRadius*.84);earth.position.y=localRadius*.25;earth.renderOrder=49;cluster.add(earth);
  const chip=new THREE.Mesh(makeIrregularSurfaceClodGeometry(id+900),Math.random()>.55?grainMat:ashMat);
  chip.scale.set(localRadius*.42,localRadius*.18,localRadius*.32);chip.position.set(-localRadius*.48,localRadius*.20,localRadius*.20);cluster.add(chip);
  const clickProxy=new THREE.Mesh(new THREE.SphereGeometry(1,8,6),new THREE.MeshBasicMaterial({transparent:true,opacity:0,depthWrite:false,colorWrite:false,side:THREE.DoubleSide}));
  clickProxy.userData.dirtClickProxy=true;clickProxy.scale.setScalar(.038/point.worldScale);clickProxy.position.y=localRadius*.12;cluster.add(clickProxy);
  const locatorGroup=new THREE.Group();locatorGroup.name='VisibleClodLocationHint';locatorGroup.visible=false;
  const locatorWorldRadius=.048,locatorRadius=locatorWorldRadius/point.worldScale;
  const locatorMaterial=new THREE.MeshBasicMaterial({color:'#ffd36b',transparent:true,opacity:.96,depthTest:false,depthWrite:false,toneMapped:false,side:THREE.DoubleSide});
  const locatorHalo=new THREE.Mesh(new THREE.TorusGeometry(locatorRadius,Math.max(.0012/point.worldScale,locatorRadius*.045),7,36),locatorMaterial);
  locatorHalo.rotation.x=Math.PI/2;locatorHalo.position.y=localRadius*.48;locatorHalo.renderOrder=1000;locatorGroup.add(locatorHalo);
  const locatorStemLength=.022/point.worldScale;
  const locatorStem=new THREE.Mesh(new THREE.CylinderGeometry(.0018/point.worldScale,.0018/point.worldScale,locatorStemLength,7),locatorMaterial);
  locatorStem.position.set(0,localRadius*.48+locatorWorldRadius*.73/point.worldScale,0);locatorStem.renderOrder=1001;locatorGroup.add(locatorStem);
  const locatorArrow=new THREE.Mesh(new THREE.ConeGeometry(.0065/point.worldScale,.014/point.worldScale,8),locatorMaterial);
  locatorArrow.rotation.z=Math.PI;locatorArrow.position.set(0,localRadius*.48+locatorWorldRadius*.36/point.worldScale,0);locatorArrow.renderOrder=1002;locatorGroup.add(locatorArrow);
  const locatorDot=new THREE.Mesh(new THREE.SphereGeometry(.0045/point.worldScale,8,6),new THREE.MeshBasicMaterial({color:'#fff0b5',transparent:true,opacity:1,depthTest:false,depthWrite:false,toneMapped:false}));
  locatorDot.position.set(0,localRadius*.48,0);locatorDot.renderOrder=1003;locatorGroup.add(locatorDot);
  cluster.add(locatorGroup);cluster.userData.locatorGroup=locatorGroup;
  cluster.traverse(o=>{if(o.isMesh){o.castShadow=true;o.receiveShadow=true;o.userData.dirtRoot=cluster;o.renderOrder=Math.max(o.renderOrder||0,49)}});
  carrierFor(point.mesh).add(cluster);duckDirtMeshes.push(cluster);
  duckCleaningClodMarkers.push({root:cluster,group:locatorGroup,halo:locatorHalo,stem:locatorStem,arrow:locatorArrow,dot:locatorDot,phase:Math.random()*Math.PI*2,baseY:locatorStem.position.y,arrowY:locatorArrow.position.y});
 }
 duck.position.copy(finalLiveDuckPosition);duck.updateMatrixWorld(true);duckDirtGroup.updateMatrixWorld(true);
 duckDirtGroup.visible=true;
 duckCleaningDirtBuilding=false;duckCleaningDirtBuildFailed=false;
 duckCleaningTotalSpots=duckDirtMeshes.length;duckCleaningRemovedSpots=0;
 duckCleaningProgressCells=0;duckCleaningProgressTarget=Math.max(1,duckCleaningTotalSpots);
 const statusEl=$('cleanStatus');
 if(statusEl)statusEl.textContent=duckCleaningTotalSpots
  ?`Placed ${duckCleaningTotalSpots} original-style 3D soil clods on the duck’s visible front surface.`
  :'No visible front surface was detected. Soil clods could not be placed.';
 if(duckCleaningTotalSpots!==DUCK_CLEANING_TARGET_CLODS)console.warn(`Expected ${DUCK_CLEANING_TARGET_CLODS} surface clods, generated ${duckCleaningTotalSpots}.`);
 if(duckCleaningMode&&!duckCleanReady&&!duck.userData.riseStart)activateDuckCleaning();
}
function launchDuckCleaningDirtBuild(){
 if(duckCleaningDirtBuilding||duckCleaningDirtBuildFailed||duckDirtMeshes.length)return;
 createDuckCleaningDirt().catch(error=>{
  duckCleaningDirtBuilding=false;duckCleaningDirtBuildFailed=true;
  console.warn('Suisui Duck soil-clod preparation failed:',error);
  const statusEl=$('cleanStatus');if(statusEl)statusEl.textContent='Surface unavailable. You can continue.';
  if(duckCleaningMode&&!duckCleanReady&&!duck?.userData?.riseStart)activateDuckCleaning();
 });
}
function createDuckCleaningBrush(){
 if(duckCleaningBrush){scene.remove(duckCleaningBrush);duckCleaningBrush=null;}
 const g=new THREE.Group();g.name='SoftConservationBrush';
 const wood=new THREE.MeshStandardMaterial({color:'#9a704a',roughness:.75});
 const brass=new THREE.MeshStandardMaterial({color:'#b99a66',metalness:.48,roughness:.42});
 const cream=new THREE.MeshStandardMaterial({color:'#e4d3b6',roughness:.95});
 const handle=new THREE.Mesh(new THREE.CylinderGeometry(.018,.026,.30,10),wood);handle.position.y=.18;g.add(handle);
 const ferrule=new THREE.Mesh(new THREE.CylinderGeometry(.036,.036,.045,12),brass);ferrule.position.y=.018;g.add(ferrule);
 // One closed, solid tapered cylinder represents the soft-bristle head:
 // narrow at the ferrule end and wider at the working end. No separate fibres.
 const head=new THREE.Mesh(new THREE.CylinderGeometry(.038,.074,.10,24,1,false),cream);
 head.position.y=-.052;g.add(head);
 // Draw the conservation brush just in front of the duck surface. Disabling
 // depth testing prevents the duck's curved triangles from hiding the brush head.
 // The fallback brush also needs self-occlusion, rather than forced
 // see-through rendering. The GLB importer will replace these meshes when ready.
 g.traverse(o=>{if(o.isMesh){o.castShadow=false;o.receiveShadow=false;o.renderOrder=120;const mats=Array.isArray(o.material)?o.material:[o.material];mats.forEach(m=>{if(m){m.depthTest=true;m.depthWrite=true;m.side=THREE.FrontSide;m.needsUpdate=true;}})}});
 applyLevel1UploadedBrush(g);g.visible=false;scene.add(g);duckCleaningBrush=g;duckCleaningBrushTargetPosition=new THREE.Vector3();duckCleaningBrushTargetQuaternion=new THREE.Quaternion();
}
function spawnDuckCleaningDust(point,normal,amount=3){
 if(!THREE||!scene)return;
 for(let i=0;i<Math.max(1,Math.min(5,amount));i++){
  const mat=new THREE.MeshBasicMaterial({color:i%2?'#c8b28f':'#a98c67',transparent:true,opacity:.34,depthWrite:false});
  const mesh=new THREE.Mesh(new THREE.SphereGeometry(.0035+Math.random()*.0025,6,5),mat);
  mesh.position.copy(point).addScaledVector(normal,.012);
  const v=normal.clone().multiplyScalar(.045+Math.random()*.07);v.x+=(Math.random()-.5)*.07;v.y+=.025+Math.random()*.05;v.z+=(Math.random()-.5)*.06;
  scene.add(mesh);duckCleaningDustParticles.push({mesh,velocity:v,life:.22+Math.random()*.10,maxLife:.32});
 }
}
function positionDuckCleaningHUD(){
 const hud=$('cleaningHUD'),panel=document.querySelector('.bottomDock .cameraPanel');
 if(!hud||!panel||!hud.classList.contains('show'))return;
 const r=panel.getBoundingClientRect();
 const width=Math.max(250,Math.min(440,r.width,window.innerWidth-20));
 hud.style.width=width+'px';
 hud.style.left='auto';
 hud.style.right=Math.max(8,window.innerWidth-r.right)+'px';
 hud.style.top='auto';
 hud.style.bottom=Math.max(8,window.innerHeight-r.top+9)+'px';
 hud.style.transform='none';
}
function updateLevel1DuckCleaningSpeech(){
 // First-level conservation reminder is part of the live guide speech in BOTH control modes.
 const speech=$('level1DuckGuideText');
 if(!speech||!duckCleaningMode)return;
 if(window.suisuiGuideMotion?.isChangingTool())return;
 const left=Math.max(0,duckCleaningTotalSpots-duckCleaningRemovedSpots);
 if(!duckCleaningTotalSpots){
  speech.textContent=level1InputMode==='mouse'
   ?'Brush slowly with your mouse, please! Be gentle so you don’t damage me.'
   :'Get Brush Marker ID2 ready. Brush slowly and gently so you don’t damage me.';
 }else if(left===0){
  speech.textContent='That’s the last clod! Thank you for brushing so carefully! Come see me on the display.';
 }else if(duckCleaningRemovedSpots===0){
  speech.textContent=level1InputMode==='mouse'
   ?`Slowly drag the brush over my soil clods with your mouse. Be gentle so you don’t damage me! ${left} left.`
   :`Slowly sweep Brush Marker ID2 over my soil clods. Be gentle so you don’t damage me! ${left} left.`;
 }else{
  speech.textContent=`Great, ${left} soil ${left===1?'clod':'clods'} left! Keep brushing slowly and gently so you don’t damage me.`;
 }
}
function updateDuckCleaningProgress(force=false){
 if(!duckCleaningTotalSpots)return;
 const now=performance.now();if(!force&&now-duckCleaningLastProgressAt<40)return;duckCleaningLastProgressAt=now;
 const pct=Math.min(100,Math.floor(duckCleaningRemovedSpots/Math.max(1,duckCleaningTotalSpots)*100));
 const fill=$('cleanProgressFill'),label=$('cleanProgressText');
 if(fill)fill.style.width=pct+'%';
 if(label)label.textContent=`${pct}% · ${duckCleaningRemovedSpots}/${duckCleaningTotalSpots} clods removed`;
 updateLevel1DuckCleaningSpeech();
 if(duckCleaningRemovedSpots>=duckCleaningTotalSpots){
  if(fill)fill.style.width='100%';
  if(label)label.textContent=`100% · All ${duckCleaningTotalSpots} clods removed`;
  if(duckCleanReady&&!duckCleaningFinishing)finishDuckCleaning();
 }
}

function addDuckCleaningMark(localPoint,localNormal){
 if(!duckCleaningMarkGroup||!duckCleaningMarkGeometry||!duckCleaningMarkMaterial)return;
 const mark=new THREE.Mesh(duckCleaningMarkGeometry,duckCleaningMarkMaterial);
 mark.position.copy(localPoint).addScaledVector(localNormal,.006);
 mark.quaternion.setFromUnitVectors(new THREE.Vector3(0,0,1),localNormal);
 const r=.024+Math.random()*.007;mark.scale.set(r,r*.76,1);mark.renderOrder=12;
 duckCleaningMarkGroup.add(mark);
}

function addDuckCleaningCoverage(layer,fromUV,toUV,radiusUV){
 if(!layer||!fromUV||!toUV)return 0;
 const grid=layer.grid,dx=(toUV.x-fromUV.x)*grid,dy=((1-toUV.y)-(1-fromUV.y))*grid;
 const distance=Math.hypot(dx,dy),radius=Math.max(2,Math.ceil(radiusUV*grid));
 const steps=Math.max(1,Math.ceil(distance/Math.max(1,radius*.34))),ctx=layer.ctx;
 let added=0;ctx.save();ctx.fillStyle='#000000';
 for(let i=0;i<=steps;i++){
  const t=i/steps;
  const cx=Math.max(0,Math.min(grid-1,Math.floor((fromUV.x+(toUV.x-fromUV.x)*t)*grid)));
  const cy=Math.max(0,Math.min(grid-1,Math.floor((1-(fromUV.y+(toUV.y-fromUV.y)*t))*grid)));
  for(let oy=-radius;oy<=radius;oy++)for(let ox=-radius;ox<=radius;ox++){
   if(ox*ox+oy*oy>radius*radius)continue;
   const x=cx+ox,y=cy+oy;if(x<0||x>=grid||y<0||y>=grid)continue;
   const key=y*grid+x;
   // Ignore atlas padding: count only texels estimated to belong to the actual duck surface.
   if(!layer.surfaceCells.has(key)||layer.coverageCells.has(key))continue;
   layer.coverageCells.add(key);added++;
   // Exactly the cells counted by the progress bar are erased in the alpha map.
   const px=x*layer.cellSize,py=y*layer.cellSize;
   ctx.fillRect(px,py,layer.cellSize,layer.cellSize);
  }
 }
 ctx.restore();
 if(added){layer.texture.needsUpdate=true;duckCleaningProgressCells+=added;}
 return added;
}
function removeDuckDirtSpotRoot(root,worldPoint,worldNormal){
 if(!duckCleaningMode||!duckCleanReady||!root?.userData?.dirtSpot||!scene)return false;
 const spot=root.userData.dirtSpot;
 if(spot.removed)return false;
 spot.removed=true;if(root.userData.locatorGroup)root.userData.locatorGroup.visible=false;
 duckCleaningClodMarkers=duckCleaningClodMarkers.filter(marker=>marker.root!==root);
 duckCleaningRemovedSpots++;
 const normal=worldNormal?.clone()?.normalize()||new THREE.Vector3(0,0,1);
 const point=worldPoint?.clone()||root.getWorldPosition(new THREE.Vector3());
 // Detach the clod while preserving its world transform, then let it tumble away.
 scene.attach(root);
 const rootMeshes=[];root.traverse(o=>{if(o.isMesh){rootMeshes.push(o);const mats=Array.isArray(o.material)?o.material:[o.material];mats.forEach(m=>{m.transparent=true;m.depthWrite=false})}});
 duckDirtMeshes=duckDirtMeshes.filter(item=>item!==root);
 const velocity=normal.clone().multiplyScalar(.13+Math.random()*.10);velocity.x+=(Math.random()-.5)*.10;velocity.y+=.10+Math.random()*.08;velocity.z+=(Math.random()-.5)*.08;
 duckCleaningFallingClods.push({root,velocity,angular:new THREE.Vector3((Math.random()-.5)*5,(Math.random()-.5)*5,(Math.random()-.5)*5),life:.92,maxLife:.92,meshes:rootMeshes});
 spawnDuckCleaningDust(point,normal,5);
 updateDuckCleaningProgress(true);
 const statusEl=$('cleanStatus'),left=duckCleaningTotalSpots-duckCleaningRemovedSpots;
 if(statusEl)statusEl.textContent=left>0
  ?`Clod removed · ${duckCleaningRemovedSpots}/${duckCleaningTotalSpots} cleared · ${left} remaining.`
  :`All ${duckCleaningTotalSpots} clods removed. The original ceramic glaze is revealed.`;
 toast(left>0?`✓ Clod removed · ${duckCleaningRemovedSpots}/${duckCleaningTotalSpots}`:'✨ All soil removed. Suisui Duck is restored!');
 return true;
}
function brushDuckAtScreen(clientX,clientY,allowClean=true){
 if(!duckCleaningMode||!duckCleanReady||!duck||!duck.visible||!camera||!raycaster)return false;
 const rect=canvas.getBoundingClientRect();if(!rect.width||!rect.height)return false;
 pointerNdc.set(((clientX-rect.left)/rect.width)*2-1,-((clientY-rect.top)/rect.height)*2+1);
 raycaster.setFromCamera(pointerNdc,camera);duck.updateMatrixWorld(true);camera.updateMatrixWorld(true);
 // A screen-space contact fallback is important around the feet: their curved,
 // narrow surfaces can be missed by a single camera ray even when the marker is
 // visually centred over a soil clod.
 const screenContactRadius=Math.max(34,Math.min(62,rect.height*.078));
 let nearestScreenClod=null,nearestScreenDistance=Infinity;
 for(const clod of duckDirtMeshes){
  const spot=clod?.userData?.dirtSpot;
  if(!spot||spot.removed||!clod.parent||!clod.visible)continue;
  clod.updateWorldMatrix(true,false);
  const clodPoint=clod.getWorldPosition(new THREE.Vector3());
  const projected=clodPoint.clone().project(camera);
  if(projected.z<-1||projected.z>1)continue;
  const sx=rect.left+(projected.x+1)*.5*rect.width;
  const sy=rect.top+(1-projected.y)*.5*rect.height;
  const d=Math.hypot(clientX-sx,clientY-sy);
  if(d<nearestScreenDistance){nearestScreenDistance=d;nearestScreenClod=clod;}
 }
 const placeBrushAtClod=(clod)=>{
  clod.updateWorldMatrix(true,false);
  const clodPoint=clod.getWorldPosition(new THREE.Vector3());
  const clodQuaternion=clod.getWorldQuaternion(new THREE.Quaternion());
  const clodNormal=new THREE.Vector3(0,1,0).applyQuaternion(clodQuaternion).normalize();
  if(duckCleaningBrush&&duckCleaningBrushTargetPosition&&duckCleaningBrushTargetQuaternion){
   duckCleaningBrushTargetPosition.copy(clodPoint).addScaledVector(clodNormal,.175);
   duckCleaningBrushTargetQuaternion.setFromUnitVectors(new THREE.Vector3(0,1,0),clodNormal);
   duckCleaningBrush.visible=true;duckCleaningBrushLastHitAt=performance.now();
   if(!cameraRunning){duckCleaningBrush.position.copy(duckCleaningBrushTargetPosition);duckCleaningBrush.quaternion.copy(duckCleaningBrushTargetQuaternion);}
  }
  return {clodPoint,clodNormal};
 };
 // Use the projected position of the visible clod as a forgiving contact zone.
 // This bypasses grazing-angle ray misses at the feet without requiring UV data.
 if(nearestScreenClod&&nearestScreenDistance<=screenContactRadius){
  const contact=placeBrushAtClod(nearestScreenClod);
  if(allowClean){
   const removed=removeDuckDirtSpotRoot(nearestScreenClod,contact.clodPoint,contact.clodNormal);
   if(removed){duckCleaningCameraTargetRoot=null;duckCleaningCameraTargetSince=0;}
  }
  return true;
 }
 // Cast against original duck meshes only, not floating clods or scene objects.
 const surfaceHits=raycaster.intersectObjects(duckCleaningFrontMeshes.length?duckCleaningFrontMeshes:[duck],true);
 let hit=null;
 for(const candidate of surfaceHits){
  if(!candidate.face||!candidate.object?.geometry)continue;
  const candidateNormal=candidate.face.normal.clone().applyMatrix3(new THREE.Matrix3().getNormalMatrix(candidate.object.matrixWorld)).normalize();
  const towardCamera=camera.position.clone().sub(candidate.point).normalize();
  // Permit shallow, oblique foot surfaces while still rejecting surfaces facing away.
  if(candidateNormal.dot(towardCamera)<-.08)continue;
  hit=candidate;break;
 }
 if(!hit){
  // Keep the brush visible and resting at its last valid front-side contact.
  if(duckCleaningBrush&&duckCleaningBrushTargetPosition&&duckCleaningBrushTargetQuaternion&&duckCleaningBrushLastHitAt)duckCleaningBrush.visible=true;
  return false;
 }
 const normal=hit.face.normal.clone().applyMatrix3(new THREE.Matrix3().getNormalMatrix(hit.object.matrixWorld)).normalize();
 if(duckCleaningBrush&&duckCleaningBrushTargetPosition&&duckCleaningBrushTargetQuaternion){
  duckCleaningBrushTargetPosition.copy(hit.point).addScaledVector(normal,.175);
  duckCleaningBrushTargetQuaternion.setFromUnitVectors(new THREE.Vector3(0,1,0),normal);
  duckCleaningBrush.visible=true;duckCleaningBrushLastHitAt=performance.now();
  if(!cameraRunning){duckCleaningBrush.position.copy(duckCleaningBrushTargetPosition);duckCleaningBrush.quaternion.copy(duckCleaningBrushTargetQuaternion);}
 }
 duckCleaningLastWorldPoint=hit.point.clone();
 if(allowClean){
  // World-space contact remains as a secondary path for clods away from the feet.
  const brushRadiusWorld=.088;
  let target=null,targetDistance=Infinity;
  for(const clod of duckDirtMeshes){
   const spot=clod?.userData?.dirtSpot;
   if(!spot||spot.removed||!clod.parent)continue;
   clod.updateWorldMatrix(true,false);
   const clodPoint=clod.getWorldPosition(new THREE.Vector3());
   const d=clodPoint.distanceTo(hit.point);
   if(d<=brushRadiusWorld&&d<targetDistance){target=clod;targetDistance=d;}
  }
  if(target){
   const removed=removeDuckDirtSpotRoot(target,hit.point,normal);
   if(removed){duckCleaningCameraTargetRoot=null;duckCleaningCameraTargetSince=0;}
  }
 }
 return true;
}
function positionDuckCleaningBrushFromScreen(clientX,clientY,fallbackContact=null){
 // Never resurrect the brush after the last clod has been removed.
 if(!duckCleaningMode||!duckCleanReady||duckCleaningFinishing){
  if(duckCleaningBrush)duckCleaningBrush.visible=false;
  return false;
 }
 if(!duckCleaningBrush||!duckCleaningBrushTargetPosition||!duckCleaningBrushTargetQuaternion||!camera||!raycaster)return false;
 const rect=canvas.getBoundingClientRect();if(!rect.width||!rect.height)return false;
 pointerNdc.set(((clientX-rect.left)/rect.width)*2-1,-((clientY-rect.top)/rect.height)*2+1);
 raycaster.setFromCamera(pointerNdc,camera);
 const hits=raycaster.intersectObjects(duckCleaningFrontMeshes.length?duckCleaningFrontMeshes:[duck],true);
 for(const hit of hits){
  if(!hit.face||!hit.object?.geometry)continue;
  const normal=hit.face.normal.clone().applyMatrix3(new THREE.Matrix3().getNormalMatrix(hit.object.matrixWorld)).normalize();
  const towardCamera=camera.position.clone().sub(hit.point).normalize();
  if(normal.dot(towardCamera)<-.08)continue;
  duckCleaningBrushTargetPosition.copy(hit.point).addScaledVector(normal,.175);
  duckCleaningBrushTargetQuaternion.setFromUnitVectors(new THREE.Vector3(0,1,0),normal);
  duckCleaningBrush.visible=true;duckCleaningBrushLastHitAt=performance.now();
  // Camera tracking is eased in the frame loop, whereas a mouse-held brush
  // must actually move with the cursor on every drag event.
  if(level1InputMode==='mouse'&&!cameraRunning){
   duckCleaningBrush.position.copy(duckCleaningBrushTargetPosition);
   duckCleaningBrush.quaternion.copy(duckCleaningBrushTargetQuaternion);
  }
  return true;
 }
 if(fallbackContact?.point&&fallbackContact?.normal){
  duckCleaningBrushTargetPosition.copy(fallbackContact.point).addScaledVector(fallbackContact.normal,.175);
  duckCleaningBrushTargetQuaternion.setFromUnitVectors(new THREE.Vector3(0,1,0),fallbackContact.normal);
  duckCleaningBrush.visible=true;duckCleaningBrushLastHitAt=performance.now();
  if(level1InputMode==='mouse'&&!cameraRunning){
   duckCleaningBrush.position.copy(duckCleaningBrushTargetPosition);
   duckCleaningBrush.quaternion.copy(duckCleaningBrushTargetQuaternion);
  }
  return true;
 }
 return false;
}
function brushDuckSweepBetween(fromPoint,toPoint){
 if(!toPoint||!duckCleaningMode||!duckCleanReady||!duckDirtMeshes.length)return;
 const rect=canvas.getBoundingClientRect();if(!rect.width||!rect.height)return;
 const x0=fromPoint?.x??toPoint.x,y0=fromPoint?.y??toPoint.y,x1=toPoint.x,y1=toPoint.y;
 const dx=x1-x0,dy=y1-y0,lenSq=dx*dx+dy*dy;
 // Treat each camera update as one continuous capsule-shaped brush stroke.
 // Project every remaining clod once, rather than performing dozens of separate
 // raycasts and mesh projections for interpolated / side-offset sample points.
 const contactRadius=Math.max(34,Math.min(62,rect.height*.078));
 duck.updateMatrixWorld(true);camera.updateMatrixWorld(true);
 let fallbackContact=null,fallbackEndpointDistance=Infinity;
 const candidates=duckDirtMeshes.slice();
 for(const clod of candidates){
  const spot=clod?.userData?.dirtSpot;
  if(!spot||spot.removed||!clod.parent||!clod.visible)continue;
  clod.updateWorldMatrix(true,false);
  const worldPoint=clod.getWorldPosition(new THREE.Vector3());
  const projected=worldPoint.clone().project(camera);
  if(projected.z<-1||projected.z>1)continue;
  const sx=rect.left+(projected.x+1)*.5*rect.width;
  const sy=rect.top+(1-projected.y)*.5*rect.height;
  const t=lenSq>1e-6?THREE.MathUtils.clamp(((sx-x0)*dx+(sy-y0)*dy)/lenSq,0,1):0;
  const nearX=x0+dx*t,nearY=y0+dy*t;
  const distance=Math.hypot(sx-nearX,sy-nearY);
  const endpointDistance=Math.hypot(sx-x1,sy-y1);
  const clodQuaternion=clod.getWorldQuaternion(new THREE.Quaternion());
  const clodNormal=new THREE.Vector3(0,1,0).applyQuaternion(clodQuaternion).normalize();
  if(endpointDistance<fallbackEndpointDistance&&endpointDistance<=contactRadius){
   fallbackEndpointDistance=endpointDistance;
   fallbackContact={point:worldPoint.clone(),normal:clodNormal.clone()};
  }
  if(distance<=contactRadius){
   removeDuckDirtSpotRoot(clod,worldPoint.clone(),clodNormal.clone());
   duckCleaningCameraTargetRoot=null;duckCleaningCameraTargetSince=0;
  }
 }
 // The final clod can finish cleaning synchronously inside the loop above;
 // do not show or reposition the brush after that transition.
 if(!duckCleaningMode||!duckCleanReady){if(duckCleaningBrush)duckCleaningBrush.visible=false;return;}
 // Soil contact above is handled with a stroke capsule, including the feet.
 positionDuckCleaningBrushFromScreen(x1,y1,fallbackContact);
 duckCleaningLastBrushPoint={x:x1,y:y1};duckCleaningLastBrushAt=performance.now();
}
function beginDuckCleaningTransit(now){
 // Keep an already-running camera stream alive and switch its tracked marker from shovel control to brush control.
 // The 50 cm measuring bar is a useful excavation reference, but its foreground
 // silhouette can overlap the enlarged artifact in the cleaning close-up.
 if(measuringScaleGroup)measuringScaleGroup.visible=false;
 duckCleaningMode=true;duckCleanReady=false;duckCleaningFinishing=false;window.suisuiGuideMotion?.enterCleaning(level1InputMode);duckAtPedestal=false;duckCleaningCameraTargetRoot=null;duckCleaningCameraTargetSince=0;duckCleaningCameraLastCleanAt=0;if(!duckCleaningBrush)createDuckCleaningBrush();setLevel1MarkerPresentation();duckCleaningLastBrushPoint=null;duckCleaningLastBrushAt=0;duckCleaningLastUVPoint=null;duckCleaningLastUVMesh=null;duckCleaningLastWorldPoint=null;duckCleaningLastProgressAt=0;duckCleaningProgressCells=0;duckCleaningBrushLastHitAt=0;duckCleaningLastRaycastAt=0;cameraScreenTarget=null;cameraScreenSmoothed=null;
 // Dirt clods are prepared incrementally from the discovery moment; start a fallback only if needed.
 if(!duckDirtMeshes.length&&!duckCleaningDirtBuilding&&!duckCleaningDirtBuildFailed)launchDuckCleaningDirtBuild();
 if(duckDirtGroup)duckDirtGroup.visible=true;
 duckDirtMeshes.forEach(clod=>{clod.visible=true;});
 duckCleaningTotalSpots=duckDirtMeshes.length;
 duckCleaningRemovedSpots=0;
 duckCleaningProgressTarget=Math.max(1,duckCleaningTotalSpots);
 duckCleaningProgressCells=0;
 startDuckCleaningCameraTween(now,'close');
 $('cleanProgressFill').style.width='0%';$('cleanProgressText').textContent=`0% · 0/${duckCleaningTotalSpots} clods removed`;
 $('cleanStatus').textContent='Duck in view. Clear the marked clods.';
}
function activateDuckCleaning(){
 // Wait for incremental surface sampling to finish; build completion calls this again if needed.
 if(duckCleaningDirtBuilding){$('cleanStatus').textContent='Preparing surface…';return;}
 if(!duckDirtMeshes.length&&!duckCleaningDirtBuildFailed){launchDuckCleaningDirtBuild();$('cleanStatus').textContent='Preparing surface…';return;}
 if(duckDirtGroup)duckDirtGroup.visible=true;
 // Keep the six original-style clods generated on the duck's visible 3D front surface.
 duckDirtMeshes=duckDirtMeshes.slice(0,DUCK_CLEANING_TARGET_CLODS);
 duckDirtMeshes.forEach(clod=>{clod.visible=true;if(clod.userData.locatorGroup)clod.userData.locatorGroup.visible=true;});
 duckCleaningClodMarkers=duckCleaningClodMarkers.filter(marker=>marker.root&&marker.root.parent&&marker.root.visible&&duckDirtMeshes.includes(marker.root));
 duckCleaningTotalSpots=duckDirtMeshes.length;duckCleaningRemovedSpots=0;
 duckCleanReady=true;if(canvas&&level1InputMode==='mouse')canvas.style.cursor='grab';updateDuckCleaningProgress(true);$('cleaningHUD').classList.add('show');$('cleaningProgressDock').classList.add('show');positionDuckCleaningHUD();
  updateLevel1DuckCleaningSpeech();
 const excavationGuideText=$('guideText');
 if(excavationGuideText)excavationGuideText.textContent='Follow Suisui Duck’s guide in the lower-left corner to clean the six marked soil clods.';
 // Show the 3D brush resting on the duck as soon as the cleaning view opens;
 // camera marker ID3 then takes over and moves it with the user's hand.
 if(duckCleaningBrush&&canvas){
  const rect=canvas.getBoundingClientRect(),cx=rect.left+rect.width*.5,cy=rect.top+rect.height*.5;
  const seedOffsets=[[0,0],[0,-.08],[0,.08],[-.08,0],[.08,0],[0,-.16],[0,.16],[-.16,0],[.16,0]];
  for(const [ox,oy] of seedOffsets){
   brushDuckAtScreen(cx+rect.width*ox,cy+rect.height*oy,false);
   if(duckCleaningBrush.visible){
    duckCleaningBrush.position.copy(duckCleaningBrushTargetPosition);
    duckCleaningBrush.quaternion.copy(duckCleaningBrushTargetQuaternion);
    break;
   }
  }
  if(!duckCleaningBrush.visible&&duckDirtMeshes.length){
   const firstClod=duckDirtMeshes[0];firstClod.updateMatrixWorld(true);
   const frontNormal=new THREE.Vector3(0,1,0).applyQuaternion(firstClod.quaternion).normalize();
   duckCleaningBrushTargetPosition.copy(firstClod.getWorldPosition(new THREE.Vector3())).addScaledVector(frontNormal,.11);
   duckCleaningBrushTargetQuaternion.setFromUnitVectors(new THREE.Vector3(0,1,0),frontNormal);
   duckCleaningBrush.position.copy(duckCleaningBrushTargetPosition);duckCleaningBrush.quaternion.copy(duckCleaningBrushTargetQuaternion);
   duckCleaningBrush.visible=true;duckCleaningBrushLastHitAt=performance.now();
  }
 }
 $('guideText').textContent=level1InputMode==='mouse'?'Slowly drag your mouse across Suisui Duck’s soil clods. Brush gently to avoid damage.':'Use Brush Marker ID2 to sweep slowly and gently across Suisui Duck’s soil clods. Be careful not to damage it.';
 status(level1InputMode==='mouse'?'Mouse brush ready. Drag over the duck to clear all six soil clods.':'Brush marker ready. Sweep across the duck to clear all six soil clods.',true);
 $('cleanStatus').textContent=duckCleaningTotalSpots>0
  ?`${level1InputMode==='mouse'?'Mouse brush':'Brush Marker ID2'} · ${duckCleaningTotalSpots} clods remaining. Sweep across the surface.`
  :'No clods were generated. The scene retried placement in close-up.';
}
function finishDuckCleaning(){
 if(!duckCleaningMode||duckCleaningFinishing)return;
 const speech=$('level1DuckGuideText');
 if(speech)speech.textContent='All clean! Thank you for brushing away the soil. I’m heading back to the display!';
 window.suisuiGuideMotion?.finishCleaning(level1InputMode);
 duckCleaningFinishing=true;duckCleaningMode=false;duckCleanReady=false;duckCleaningPointerDown=false;duckCleaningLastBrushPoint=null;setLevel1MarkerPresentation();
 // Hide on the exact completion frame; subsequent pointer events cannot show it again.
 if(duckCleaningBrush)duckCleaningBrush.visible=false;
 if(canvas)canvas.style.cursor='default';
 $('cleaningHUD').classList.remove('show');$('cleaningProgressDock')?.classList.remove('show');
 // Keep the existing camera stream alive after cleaning. The mode has already
 // switched back to excavation, so the tracker now expects Shovel Marker ID1.
 if(cameraRunning){markerFound=false;cameraLastSeenAt=0;cameraScreenTarget=null;cameraScreenSmoothed=null;cameraWorldTarget=null;cameraWorldSmoothed=null;lastCameraPoint=null;lastPoint=null;cameraStatus('Shovel marker ID1 ready · Continue excavating and viewing artifacts.');}
 if(duckDirtGroup)duckDirtGroup.visible=false;for(const layer of duckCleaningOverlays){if(layer.overlay)layer.overlay.visible=false;}if(duckCleaningMarkGroup)duckCleaningMarkGroup.visible=false;
 duckCleaningReturnStart=performance.now();duckCleaningReturnFrom=duck.position.clone();duckCleaningReturnTo=duckDisplayTargetPosition();
 startDuckCleaningCameraTween(duckCleaningReturnStart,'home');
 $('guideText').textContent='All clods cleared. Returning to display…';
 status('Duck restored. Returning to display…',true);toast('✨ Suisui Duck’s original glaze is revealed.');
}
function updateArtifactNextDock(){
 const dock=$('artifactNextDock'),hint=$('duckInspectHint');
 if(dock)dock.classList.remove('show'); // Level 2 is entered from the upper-right button in the 3D viewer.
 if(!hint||!viewport||!camera||!THREE||currentLevel!==1||!duckAtPedestal||!duck||duckCleaningMode||duckCleaningFinishing||$('duckViewer')?.classList.contains('show')){
  hint?.classList.remove('show');return;
 }
 // Anchor the remaining CLICK TO VIEW label to the projected space just above the duck.
 const modelHeight=duckTemplate?.userData?.normalizedHeight||duck.userData?.normalizedHeight||1;
 const duckTop=duck.position.clone().add(new THREE.Vector3(0,modelHeight*.5,0));
 const labelAnchor=duckTop.clone().add(new THREE.Vector3(0,.125,0));
 const anchorNdc=labelAnchor.project(camera);
 if(anchorNdc.z < -1 || anchorNdc.z > 1 || Math.abs(anchorNdc.x)>1.08 || Math.abs(anchorNdc.y)>1.08){hint.classList.remove('show');return;}
 const anchorX=(anchorNdc.x*.5+.5)*viewport.clientWidth-12; // Nudge the projected label slightly left of the duck's vertical centerline.
 const anchorY=(-anchorNdc.y*.5+.5)*viewport.clientHeight+12; // Move CLICK TO VIEW down 12px over the display pedestal.
 hint.style.left=anchorX+'px';hint.style.top=anchorY+'px';hint.classList.add('show');
}
function updateDuckCleaningPresentation(now,dt=1/60){
 if(duckCleaningMode&&duckCleanReady){
  for(const marker of duckCleaningClodMarkers){
   if(!marker.root?.parent||!marker.group?.visible)continue;
   const wave=.5+.5*Math.sin(now*.0052+marker.phase);
   const pulse=1+.16*Math.sin(now*.0052+marker.phase);
   marker.halo.scale.setScalar(pulse);
   marker.halo.material.opacity=.70+.28*wave;
   marker.stem.position.y=marker.baseY+.004*Math.sin(now*.004+marker.phase);
   marker.arrow.position.y=marker.arrowY+.005*Math.sin(now*.004+marker.phase+.6);
   marker.dot.material.opacity=.72+.28*wave;
  }
 }
 if(duckCleaningCameraTween&&camera){
  const t=Math.min(1,(now-duckCleaningCameraTween.start)/duckCleaningCameraTween.duration),e=t*t*(3-2*t),tw=duckCleaningCameraTween;
  camera.position.lerpVectors(tw.fromPosition,tw.toPosition,e);camera.quaternion.slerpQuaternions(tw.fromQuaternion,tw.toQuaternion,e);camera.fov=tw.fromFov+(tw.toFov-tw.fromFov)*e;camera.updateProjectionMatrix();
  if(t>=1){camera.position.copy(tw.toPosition);camera.quaternion.copy(tw.toQuaternion);camera.fov=tw.toFov;camera.updateProjectionMatrix();duckCleaningCameraTween=null;}
 }
 if(duckCleaningReturnStart&&duck&&duckCleaningReturnFrom&&duckCleaningReturnTo){
  const t=Math.min(1,(now-duckCleaningReturnStart)/1900),e=t<.5?4*t*t*t:1-Math.pow(-2*t+2,3)/2;
  duck.position.lerpVectors(duckCleaningReturnFrom,duckCleaningReturnTo,e);duck.rotation.y=.18+Math.sin(now*.0004)*.012;
  if(t>=1){duck.position.copy(duckCleaningReturnTo);duckCleaningReturnStart=0;duckCleaningReturnFrom=null;duckCleaningReturnTo=null;duckCleaningFinishing=false;duckAtPedestal=true;
   updateLevel1CompletionUI();
   if(measuringScaleGroup)measuringScaleGroup.visible=true;
   $('guideText').textContent='Duck restored. Select it to inspect the 3D model.';
   const completedDuckGuideText=$('level1DuckGuideText');
   if(completedDuckGuideText)completedDuckGuideText.textContent='I’m Suisui Duck! I’m all clean now. Click me on the display to view my 3D model!';
   $('discoveryModal').classList.remove('show');status('Duck restored. Continue from the display.',true);toast('Artifact restored. Select to inspect.');
  }
 }
 for(let i=duckCleaningFallingClods.length-1;i>=0;i--){
  const p=duckCleaningFallingClods[i];p.life-=dt;p.velocity.y-=1.35*dt;
  p.root.position.addScaledVector(p.velocity,dt);p.root.rotation.x+=p.angular.x*dt;p.root.rotation.y+=p.angular.y*dt;p.root.rotation.z+=p.angular.z*dt;
  const alpha=Math.max(0,p.life/p.maxLife);
  for(const mesh of p.meshes){const mats=Array.isArray(mesh.material)?mesh.material:[mesh.material];for(const mat of mats)mat.opacity=alpha;}
  if(p.life<=0){
   scene.remove(p.root);p.root.traverse(o=>{if(o.isMesh){if(o.geometry)o.geometry.dispose();const mats=Array.isArray(o.material)?o.material:[o.material];mats.forEach(m=>m.dispose())}});
   duckCleaningFallingClods.splice(i,1);
  }
 }
 for(let i=duckCleaningDustParticles.length-1;i>=0;i--){const p=duckCleaningDustParticles[i];p.life-=.016;p.velocity.y-=.16*.016;p.mesh.position.addScaledVector(p.velocity,.016);p.mesh.material.opacity=Math.max(0,p.life/p.maxLife*.62);p.mesh.scale.multiplyScalar(.985);if(p.life<=0){scene.remove(p.mesh);p.mesh.geometry.dispose();p.mesh.material.dispose();duckCleaningDustParticles.splice(i,1);}}
}
function clearDuckCleaningState(){
 duckCleaningDirtBuildToken++;duckCleaningDirtBuilding=false;duckCleaningDirtBuildFailed=false;
 duckCleaningMode=false;setLevel1MarkerPresentation();
 if(canvas)canvas.style.cursor='default';
 duckCleanReady=false;duckCleaningPointerDown=false;duckCleaningFinishing=false;duckCleaningLastBrushPoint=null;duckCleaningLastBrushAt=0;duckCleaningLastUVPoint=null;duckCleaningLastUVMesh=null;duckCleaningLastWorldPoint=null;duckCleaningCameraTargetRoot=null;duckCleaningCameraTargetSince=0;duckCleaningCameraLastCleanAt=0;duckCleaningProgressCells=0;duckCleaningTotalSpots=0;duckCleaningRemovedSpots=0;duckDirtMeshes=[];duckCleaningClodMarkers=[];duckCleaningReturnStart=0;duckCleaningReturnFrom=null;duckCleaningReturnTo=null;duckCleaningCameraTween=null;duckCleaningCameraHome=null;
 $('cleaningHUD')?.classList.remove('show');$('cleaningProgressDock')?.classList.remove('show');
 if(duckCleaningBrush){scene?.remove(duckCleaningBrush);duckCleaningBrush.traverse(o=>{if(o.isMesh){o.geometry.dispose();if(o.material)o.material.dispose()}});duckCleaningBrush=null;}
 if(duckDirtGroup&&duck){duck.remove(duckDirtGroup);const resources=new Set();duckDirtGroup.traverse(o=>{if(o.isMesh){if(o.geometry)resources.add(o.geometry);if(Array.isArray(o.material))o.material.forEach(m=>resources.add(m));else if(o.material)resources.add(o.material)}});resources.forEach(r=>r.dispose());duckDirtGroup=null;duckDirtMeshes=[];}
 disposeDuckCleaningSurfaceFilm();
 if(duckCleaningMarkGroup&&duck){duck.remove(duckCleaningMarkGroup);duckCleaningMarkGroup=null;}if(duckCleaningMarkGeometry){duckCleaningMarkGeometry.dispose();duckCleaningMarkGeometry=null;}if(duckCleaningMarkMaterial){duckCleaningMarkMaterial.dispose();duckCleaningMarkMaterial=null;}
 duckCleaningBrushLastHitAt=0;duckCleaningLastRaycastAt=0;duckCleaningBrushTargetPosition=null;duckCleaningBrushTargetQuaternion=null;cameraScreenTarget=null;cameraScreenSmoothed=null;cameraWorldTarget=null;cameraWorldSmoothed=null;cameraLastSeenAt=0;
 for(const p of duckCleaningDustParticles){scene?.remove(p.mesh);p.mesh.geometry.dispose();p.mesh.material.dispose();}duckCleaningDustParticles=[];
 for(const p of duckCleaningFallingClods){scene?.remove(p.root);p.root.traverse(o=>{if(o.isMesh){if(o.geometry)o.geometry.dispose();const mats=Array.isArray(o.material)?o.material:[o.material];mats.forEach(m=>m.dispose())}});}duckCleaningFallingClods=[];
}

function revealDuck(){
 if(duckFound)return;
 duckFound=true;duckWelcomePending=true;duckAtPedestal=false;duck.visible=true;
 // Discovery automatically starts the emergence animation; no mouse click is required.
 duck.position.set(DUCK_X,PIT_BOTTOM_Y+.03,DUCK_Z);duck.rotation.set(0,0,0);
 duck.userData.riseStart=0;duck.userData.riseFromY=duck.position.y;duck.userData.transferStart=0;duck.userData.transferFrom=null;duck.userData.transferTo=null;
 // Prepare exactly six visible soil clods while the duck rises and moves into the cleaning view.
 duckCleaningProgressCells=0;duckCleaningLastBrushPoint=null;duckCleaningLastUVPoint=null;duckCleaningLastUVMesh=null;duckCleaningLastWorldPoint=null;
 launchDuckCleaningDirtBuild();
 if(discoveryMarker)discoveryMarker.visible=false;
 $('discoveryCallout').classList.remove('show');
 $('guideText').textContent='Suisui Duck found! Watch it rise, then brush away the six marked soil clods with the camera.';
 status('Suisui Duck found! It is rising automatically.',true);
 toast('Suisui Duck found! Watch it rise from the soil.');
 welcomeDuckOut();
}
function welcomeDuckOut(){
 if(!duckWelcomePending||!duck)return;
 duckWelcomePending=false;$('discoveryCallout').classList.remove('show');if(discoveryMarker)discoveryMarker.visible=false;
 duck.userData.riseFromY=duck.position.y;duck.userData.riseStart=performance.now();
 $('guideText').textContent='The duck is emerging. Suisui Duck will explain the cleaning step in the lower-left corner.';
 status('Suisui Duck is rising…',true);toast('✨ Suisui Duck is emerging!');
}
function digAt(x,z,dx=0,dz=0,touchedColumns=new Set()){
 if(Math.abs(x)>HALF_W-.35||Math.abs(z)>HALF_D-.35)return;placeLevel1ShovelInsidePit(x,z);tool.rotation.y=toolYaw;createPatch(x,z);let hit=0;
 const center=getColumnAt(x,z),range=Math.ceil((DIG_RADIUS+.34)/SOIL_SPACING),ix0=center?center.ix:Math.round((x-soilStartX)/SOIL_SPACING),iz0=center?center.iz:Math.round((z-soilStartZ)/SOIL_SPACING),now=performance.now();
 for(let ix=Math.max(0,ix0-range);ix<=Math.min(soilNX-1,ix0+range);ix++)for(let iz=Math.max(0,iz0-range);iz<=Math.min(soilNZ-1,iz0+range);iz++){
  const col=soilGrid[ix]?.[iz];if(!col||!col.interactive||touchedColumns.has(col))continue;const dist=Math.hypot(col.x-x,col.z-z);if(dist>DIG_RADIUS+.12)continue;if(now-col.lastDugAt<110)continue;if(col.depth===0&&col.surfaceShard&&!col.surfaceShard.moved)continue;const top=col.layers.find(c=>c.active&&!c.removed);if(!top)continue;touchedColumns.add(col);col.lastDugAt=now;launchSoil(top,x,z,dx,dz);hit++;
 }
 updateShardExposure(x,z);for(const sh of nearbyShards(x,z,DIG_RADIUS+.75)){if(sh.covered||sh.collected||sh.collecting)continue;const d=Math.hypot(sh.mesh.position.x-x,sh.mesh.position.z-z);if(d<DIG_RADIUS+sh.radius*.45){exposeShard(sh,x,z,dx,dz);hit++;}}
 const foundVessel=updatePorcelainArtifactExposure(x,z);if(foundVessel)hit++;
 if(!normalShardHintShown&&nearbyShards(x,z,DIG_RADIUS+.55).some(sh=>!sh.covered&&!sh.special&&Math.hypot(sh.mesh.position.x-x,sh.mesh.position.z-z)<.26)){normalShardHintShown=true;toast('Move broken sherds aside. Collect the five artifacts.');}
 spawnDust(x,z,dx,dz);updateProgress();status(hit?`Soil cleared: ${hit} soil chunks or shards moved`:'Turning the surface soil');$('actionStatus').classList.add('active');
 const centerColumn=getColumnAt(DUCK_X,DUCK_Z);
  // Prewarm the async clod builder one layer before discovery.
  if(!duckFound&&centerColumn&&centerColumn.depth>=SOIL_LAYER_COUNT-1&&nearDuckRemoved>=27&&!duckCleaningDirtBuilding&&!duckDirtMeshes.length&&!duckCleaningDirtBuildFailed){
   if(duck)launchDuckCleaningDirtBuild();
  }
  if(!duckFound&&centerColumn&&centerColumn.depth>=SOIL_LAYER_COUNT&&nearDuckRemoved>=35)revealDuck();
}
function worldPoint(clientX,clientY){
 const rect=canvas.getBoundingClientRect();if(!rect.width||!rect.height)return null;
 pointerNdc.set(((clientX-rect.left)/rect.width)*2-1,-((clientY-rect.top)/rect.height)*2+1);raycaster.setFromCamera(pointerNdc,camera);
 // Avoid raycasting every pointer event against the 2,301-instance terrain mesh. Iteratively intersect the likely local ground height instead.
 const out=pointerHitPoint;let y=SURFACE_Y;
 for(let i=0;i<3;i++){
  groundPlane.constant=-y;if(!raycaster.ray.intersectPlane(groundPlane,out))return null;
  const col=getColumnAt(out.x,out.z),nextY=col&&col.interactive?SURFACE_Y-col.depth*SOIL_LAYER_STEP:SURFACE_Y;
  if(Math.abs(nextY-y)<.001)break;y=nextY;
 }
 return out;
}
function moveTo(p,active){if(!p)return;const x=THREE.MathUtils.clamp(p.x,-HALF_W+.43,HALF_W-.43),z=THREE.MathUtils.clamp(p.z,-HALF_D+.43,HALF_D-.43);placeLevel1ShovelInsidePit(x,z);if(lastPoint){const dx=x-lastPoint.x,dz=z-lastPoint.z,dist=Math.hypot(dx,dz);if(dist>.002){toolYaw=Math.atan2(dx,dz);tool.rotation.y=toolYaw;if(active){const n=Math.max(1,Math.ceil(dist/.23)),touched=new Set();for(let i=1;i<=n;i++){const t=i/n;digAt(lastPoint.x+dx*t,lastPoint.z+dz*t,dx/n,dz/n,touched)}}}}else if(active){digAt(x,z,0,0,new Set())}lastPoint={x,z}}
function collectedPorcelainAtScreen(clientX,clientY){
 if(!camera||!raycaster||!canvas)return null;
 const available=porcelainArtifacts.filter(a=>a.collected&&!a.collecting&&a.mesh.visible);
 if(!available.length)return null;
 const rect=canvas.getBoundingClientRect();if(!rect.width||!rect.height)return null;
 const ndc=new THREE.Vector2(((clientX-rect.left)/rect.width)*2-1,-((clientY-rect.top)/rect.height)*2+1);
 raycaster.setFromCamera(ndc,camera);
 const hits=raycaster.intersectObjects(available.map(a=>a.mesh),true);if(!hits.length)return null;
 const hitObject=hits[0].object;
 return available.find(a=>{for(let node=hitObject;node;node=node.parent)if(node===a.mesh)return true;return false;})||null;
}
function pointerDown(e){
 if(e.pointerType==='touch'&&!e.isPrimary)return;
 if(currentLevel===2){e.preventDefault();if(ritualInputMode==='mouse'&&e.button===0){canvas.setPointerCapture?.(e.pointerId);ritualPointerDownAt(e.clientX,e.clientY);}return;}
 if(currentLevel!==1||level1InputMode===null){e.preventDefault();return;}
 if(duckCleaningMode){
  e.preventDefault();
  if(level1InputMode==='mouse'&&duckCleanReady&&e.button===0){
   duckCleaningPointerDown=true;
   // Picking up the soft brush is not a cleaning stroke: only movement while
   // the primary button is held can remove a clod.
   duckCleaningLastBrushPoint={x:e.clientX,y:e.clientY};
   canvas.setPointerCapture?.(e.pointerId);
   canvas.style.cursor='grabbing';
   positionDuckCleaningBrushFromScreen(e.clientX,e.clientY);
  }
  return;
 }
 if(!cameraRunning){const foundPorcelain=collectedPorcelainAtScreen(e.clientX,e.clientY);if(foundPorcelain){e.preventDefault();openPorcelainViewer(foundPorcelain);return;}}
 if(duckFound&&duck&&duck.visible&&scene&&camera&&raycaster){
  const rect=canvas.getBoundingClientRect(),p=new THREE.Vector2(((e.clientX-rect.left)/rect.width)*2-1,-((e.clientY-rect.top)/rect.height)*2+1);
  raycaster.setFromCamera(p,camera);const hits=raycaster.intersectObject(duck,true);
  if(hits.length){
   e.preventDefault();
   if(duckWelcomePending){welcomeDuckOut();return;}
   if(duckAtPedestal){openDuckViewer();return;}
   // Prevent an accidental click from digging while the duck is emerging or moving to its display.
   status('Emerging…',true);return;
  }
 }
 if(cameraRunning||level1InputMode!=='mouse')return;dragging=true;lastPoint=null;lastPatchPoint=null;canvas.setPointerCapture?.(e.pointerId);const p=worldPoint(e.clientX,e.clientY);if(p)moveTo(p,true)
}
function pointerMove(e){if(e.pointerType==='touch'&&!e.isPrimary)return;if(currentLevel===2){if(ritualInputMode==='mouse')ritualPointerMoveAt(e.clientX,e.clientY);return;}if(currentLevel!==1||level1InputMode===null)return;if(duckCleaningMode){if(level1InputMode==='mouse'&&duckCleanReady){canvas.style.cursor=duckCleaningPointerDown?'grabbing':'grab';if(duckCleaningPointerDown)brushDuckSweepBetween(duckCleaningLastBrushPoint,{x:e.clientX,y:e.clientY});else positionDuckCleaningBrushFromScreen(e.clientX,e.clientY);}return;}if(cameraRunning||level1InputMode!=='mouse')return;if(!dragging){const inspectable=collectedPorcelainAtScreen(e.clientX,e.clientY);canvas.style.cursor=inspectable?'pointer':'crosshair';}const p=worldPoint(e.clientX,e.clientY);if(p){if(dragging)moveTo(p,true);else{placeLevel1ShovelInsidePit(p.x,p.z);}}}
function pointerUp(e){if(e?.pointerType==='touch'&&!e.isPrimary)return;if(currentLevel===2){if(ritualInputMode==='mouse')ritualPointerUpAt(e?.clientX,e?.clientY);return;}if(duckCleaningMode){duckCleaningPointerDown=false;duckCleaningLastBrushPoint=null;if(canvas)canvas.style.cursor=level1InputMode==='mouse'&&duckCleanReady?'grab':'default';return;}dragging=false;lastPoint=null;lastPatchPoint=null}
function updateProgress(force=false){const now=performance.now();if(!force&&now-lastProgressAt<100)return;lastProgressAt=now;const n=removedCount,percent=Math.round(Math.min(100,n/Math.max(1,soil.length)*100));$('progressValue').textContent=percent;$('progressFill').style.width=percent+'%';$('dugCount').textContent=n;$('shardCount').textContent=collectedCount;const hud=$('collectHudCount');if(hud)hud.textContent=collectedCount+' / '+PORCELAIN_ARTIFACT_COUNT}
function physics(dt){
 const g=9.81;
 for(const b of debris){
  b.life-=dt;b.velocity.y-=g*dt;
  b.mesh.position.addScaledVector(b.velocity,dt);
  b.mesh.rotation.x+=b.angular.x*dt;b.mesh.rotation.y+=b.angular.y*dt;b.mesh.rotation.z+=b.angular.z*dt;
  if(b.mesh.position.y<b.floorY){
   b.mesh.position.y=b.floorY;
   const restitution=b.restitution??.06;
   if(b.velocity.y<-.3)b.velocity.y=-b.velocity.y*restitution;else b.velocity.y=0;
   const friction=b.friction??.14;
   b.velocity.x*=Math.pow(friction,dt);b.velocity.z*=Math.pow(friction,dt);
   b.angular.multiplyScalar(Math.pow(.10,dt));
  }else{
   b.velocity.x*=Math.pow(.94,dt);b.velocity.z*=Math.pow(.94,dt);
  }
  const maxX=HALF_W-.36,maxZ=HALF_D-.36;
  if(b.mesh.position.x<-maxX||b.mesh.position.x>maxX){b.mesh.position.x=THREE.MathUtils.clamp(b.mesh.position.x,-maxX,maxX);b.velocity.x*=-.08}
  if(b.mesh.position.z<-maxZ||b.mesh.position.z>maxZ){b.mesh.position.z=THREE.MathUtils.clamp(b.mesh.position.z,-maxZ,maxZ);b.velocity.z*=-.08}
 }
 // Only recheck shards attached to columns whose depth changed. The previous version scanned every shard during digging.
 if(dirtyTerrainColumns.size){
  const affectedShards=new Set();
  for(const col of dirtyTerrainColumns){if(col.shards)for(const s of col.shards)affectedShards.add(s)}
  dirtyTerrainColumns.clear();
  for(const s of affectedShards){
   if(s.covered||s.collected||s.collecting||s.physicsActive)continue;
   const targetFloor=getShardRestY(s,s.mesh.position.x,s.mesh.position.z),previousFloor=s.floorY;
   if(Math.abs(targetFloor-previousFloor)>.004){
    s.floorY=targetFloor;
    if(targetFloor<previousFloor-.008&&s.mesh.position.y>targetFloor+.012){s.physicsActive=true;if(s.velocity.y>-.16)s.velocity.y=-.16;activePhysicsShards.add(s)}
    else if(s.mesh.position.y<targetFloor){s.mesh.position.y=targetFloor;if(s.velocity.y<0)s.velocity.y=0;if(s.batch)syncShardInstance(s)}
   }else{s.floorY=targetFloor;}
  }
  shardFloorRevision=terrainRevision;
 }
 // Spatially-bucketed contacts: only nearby clods and exposed sherds collide. Low restitution and mass-weighted correction avoid rubbery bouncing.
 const moving=debris.slice();for(const s of activePhysicsShards){if(!s.covered&&!s.collected&&!s.collecting&&s.physicsActive)moving.push({mesh:s.mesh,velocity:s.velocity,angular:s.angular,radius:s.radius,floorY:s.floorY,kind:'shard',mass:s.mass||.5,dynamic:true,friction:.28,restitution:.07});}
 const duckEmerging=!!(duckFound&&duck?.userData?.riseStart);
  // Avoid the expensive debris/shard collision-pair pass during the reveal animation.
  if(moving.length>1&&!duckEmerging){
  const cellSize=.58,buckets=new Map();
  moving.forEach((o,id)=>{o._collisionId=id;const cx=Math.floor(o.mesh.position.x/cellSize),cz=Math.floor(o.mesh.position.z/cellSize);o._bucketX=cx;o._bucketZ=cz;const key=cx+','+cz;if(!buckets.has(key))buckets.set(key,[]);buckets.get(key).push(o)});
  for(const a of moving){
   for(let ox=-1;ox<=1;ox++)for(let oz=-1;oz<=1;oz++){const bucket=buckets.get((a._bucketX+ox)+','+(a._bucketZ+oz));if(!bucket)continue;for(const b of bucket){if(b._collisionId<=a._collisionId)continue;
    const dx=b.mesh.position.x-a.mesh.position.x,dz=b.mesh.position.z-a.mesh.position.z,dy=b.mesh.position.y-a.mesh.position.y,dist=Math.hypot(dx,dz),min=a.radius+b.radius;if(dist>min||Math.abs(dy)>.30)continue;
    const l=dist||.001,nx=dx/l,nz=dz/l,over=min-dist,invA=1/(a.mass||.5),invB=1/(b.mass||.5),invSum=invA+invB;
    a.mesh.position.x-=nx*over*(invA/invSum);a.mesh.position.z-=nz*over*(invA/invSum);b.mesh.position.x+=nx*over*(invB/invSum);b.mesh.position.z+=nz*over*(invB/invSum);
    const rel=(b.velocity.x-a.velocity.x)*nx+(b.velocity.z-a.velocity.z)*nz;if(rel<0){const e=Math.min(a.restitution??.06,b.restitution??.07),impulse=-((1+e)*rel)/invSum;a.velocity.x-=impulse*nx*invA;a.velocity.z-=impulse*nz*invA;b.velocity.x+=impulse*nx*invB;b.velocity.z+=impulse*nz*invB}
   }}
  }
 }
 for(let i=debris.length-1;i>=0;i--){const b=debris[i];if(b.life<=0){scene.remove(b.mesh);b.mesh.visible=false;debris.splice(i,1)}}
 for(const s of Array.from(activePhysicsShards)){
  if(s.collecting){const t=Math.min(1,(performance.now()-s.collectionStart)/(s.collectionDuration*1000)),ease=t*t*(3-2*t);s.mesh.position.lerpVectors(s.collectFrom,s.collectTo,ease);s.mesh.position.y+=Math.sin(t*Math.PI)*.62;s.mesh.rotation.x=(s.homeRX||0)*(1-ease);s.mesh.rotation.z=(s.homeRZ||0)*(1-ease);s.mesh.rotation.y=(s.homeRot||0)+s.collectionTargetYaw*t;s.mesh.scale.copy(s.collectFromScale).multiplyScalar(1-.34*ease);if(t>=1){s.collecting=false;s.collected=true;activePhysicsShards.delete(s);s.mesh.position.copy(s.collectTo);s.mesh.rotation.set(0,s.collectionTargetYaw,0);s.mesh.scale.copy(s.collectFromScale).multiplyScalar(.66);s.velocity.set(0,0,0);s.angular.set(0,0,0);collectedCount++;if(collectedCount>MAX_TRAY_DISPLAY)s.mesh.visible=false;updateProgress(true);status(`Shard added to specimen tray: ${collectedCount} items`);if(collectedCount===1||collectedCount%5===0)toast(`Collected · ${collectedCount}/${PORCELAIN_ARTIFACT_COUNT}`);if(collectedCount===SPECIAL_COLLECTIBLE_COUNT)toast('All five artifacts found!')}continue;}
  if(s.covered||s.collected){activePhysicsShards.delete(s);continue;}
  if(!s.physicsActive){activePhysicsShards.delete(s);continue;}
  const targetFloor=getShardRestY(s,s.mesh.position.x,s.mesh.position.z),previousFloor=s.floorY;
  if(Math.abs(targetFloor-previousFloor)>.004){
   s.floorY=targetFloor;
   if(targetFloor<previousFloor-.008&&s.mesh.position.y>targetFloor+.012){if(s.velocity.y>-.16)s.velocity.y=-.16;}
   else if(s.mesh.position.y<targetFloor){s.mesh.position.y=targetFloor;if(s.velocity.y<0)s.velocity.y=0;}
  }else{s.floorY=targetFloor;}
  s.velocity.y-=g*dt;s.mesh.position.addScaledVector(s.velocity,dt);s.mesh.rotation.x+=s.angular.x*dt;s.mesh.rotation.y+=s.angular.y*dt;s.mesh.rotation.z+=s.angular.z*dt;
  if(s.mesh.position.y<s.floorY){s.mesh.position.y=s.floorY;if(s.velocity.y<-.25)s.velocity.y=-s.velocity.y*.025;else s.velocity.y=0;const contactDamp=Math.pow(.16,dt);s.velocity.x*=contactDamp;s.velocity.z*=contactDamp;const roll=Math.min(.12,Math.hypot(s.velocity.x,s.velocity.z)*.22);s.angular.x+=s.velocity.z*roll;s.angular.z-=s.velocity.x*roll;s.angular.multiplyScalar(Math.pow(.24,dt))}
  else{s.velocity.x*=Math.pow(.90,dt);s.velocity.z*=Math.pow(.90,dt)}
  const maxX=HALF_W-.36,maxZ=HALF_D-.36;if(s.mesh.position.x<-maxX||s.mesh.position.x>maxX){s.mesh.position.x=THREE.MathUtils.clamp(s.mesh.position.x,-maxX,maxX);s.velocity.x*=-.04}if(s.mesh.position.z<-maxZ||s.mesh.position.z>maxZ){s.mesh.position.z=THREE.MathUtils.clamp(s.mesh.position.z,-maxZ,maxZ);s.velocity.z*=-.04}
  const speedXZ=Math.hypot(s.velocity.x,s.velocity.z),spin=Math.hypot(s.angular.x,s.angular.y,s.angular.z);if(s.mesh.position.y<=s.floorY+.002&&speedXZ<.025&&Math.abs(s.velocity.y)<.04&&spin<.045){s.velocity.set(0,0,0);s.angular.set(0,0,0);s.mesh.position.y=s.floorY;s.physicsActive=false;activePhysicsShards.delete(s);}
  if(s.batch)syncShardInstance(s);
 }
 for(let i=dust.length-1;i>=0;i--){const p=dust[i];p.life-=dt;p.velocity.y-=3*dt;p.mesh.position.addScaledVector(p.velocity,dt);p.mesh.material.opacity=Math.max(0,p.life);if(p.life<=0){scene.remove(p.mesh);p.mesh.material.dispose();dust.splice(i,1)}}
 for(let i=patches.length-1;i>=0;i--){const p=patches[i];p.life-=dt;p.disk.material.opacity=Math.max(0,p.life*.22);if(p.life<0){scene.remove(p.disk);p.disk.material.dispose();patches.splice(i,1)}}
 if(duckFound&&duck.userData.riseStart){
  const now=performance.now(),riseT=Math.min(1,(now-duck.userData.riseStart)/1500),riseFromY=Number.isFinite(duck.userData.riseFromY)?duck.userData.riseFromY:(PIT_BOTTOM_Y+.03),pitTargetY=SURFACE_Y-.10;
  // Discovery automatically triggers the full emergence: lift to ground level, then move to the cleaning view.
  duck.position.y=riseFromY+(pitTargetY-riseFromY)*(1-Math.pow(1-riseT,3));
  if(riseT>=1){
   duck.position.y=pitTargetY;
   if(!duck.userData.transferStart){duck.userData.transferStart=now;duck.userData.transferFrom=duck.position.clone();duck.userData.transferTo=duckCleaningTargetPosition();beginDuckCleaningTransit(now);status('Suisui Duck is moving slowly toward the camera for a gentle cleaning',true)}
   const transferT=Math.min(1,(now-duck.userData.transferStart)/1500),ease=transferT<.5?4*transferT*transferT*transferT:1-Math.pow(-2*transferT+2,3)/2;
   duck.position.lerpVectors(duck.userData.transferFrom,duck.userData.transferTo,ease);duck.rotation.y=.18+Math.sin(now*.00055)*.018;
   if(transferT>=1&&!duckCleanReady){
    duck.position.copy(duck.userData.transferTo);duck.userData.riseStart=0;duck.userData.transferStart=0;
    activateDuckCleaning();
   }
  }
 }
 if(discoveryMarker&&discoveryMarker.visible){
  const t=performance.now()*.0028,ring=discoveryMarker.userData.ring,ring2=discoveryMarker.userData.ring2;
  ring.rotation.y+=dt*.85;ring2.rotation.y-=dt*1.05;
  const pulse=1+.095*Math.sin(t);ring.scale.setScalar(pulse);ring2.scale.setScalar(1.02+.10*Math.sin(t+1.1));
  discoveryMarker.userData.ringMat.opacity=.78+.18*(.5+.5*Math.sin(t));discoveryMarker.userData.ringMat2.opacity=.46+.33*(.5+.5*Math.sin(t+1));
  discoveryMarker.userData.beamMat.opacity=.22+.20*(.5+.5*Math.sin(t));
  discoveryMarker.userData.sprite.position.y=1.97+.055*Math.sin(t*1.1);
 }
 flushRenderBatches();
}
let lastFrame=performance.now();function updateCameraToolMotion(now,dt){
 if(!cameraRunning||!cameraLastSeenAt)return;
 const age=now-cameraLastSeenAt;
 if(age>420){
  if(duckCleaningMode){duckCleaningLastBrushPoint=null;}
  else if(tool){tool.visible=false;if(brushRing)brushRing.visible=false;lastPoint=null;cameraWorldSmoothed=null;}
  return;
 }
 const alpha=1-Math.exp(-dt/(duckCleaningMode?.022:.018));
 if(duckCleaningMode){
  if(duckCleaningBrush&&duckCleaningBrush.visible&&duckCleaningBrushTargetPosition&&duckCleaningBrushTargetQuaternion){const brushAlpha=1-Math.exp(-dt/.045);duckCleaningBrush.position.lerp(duckCleaningBrushTargetPosition,brushAlpha);duckCleaningBrush.quaternion.slerp(duckCleaningBrushTargetQuaternion,brushAlpha);}
  if(!duckCleanReady)return;
  if(!cameraScreenTarget){
   duckCleaningCameraTargetRoot=null;duckCleaningCameraTargetSince=0;duckCleaningLastBrushPoint=null;
   return; // Keep the brush resting on the last valid duck-surface point until tracking resumes.
  }
  if(!cameraScreenSmoothed)cameraScreenSmoothed={x:cameraScreenTarget.x,y:cameraScreenTarget.y};
  const dx=cameraScreenTarget.x-cameraScreenSmoothed.x,dy=cameraScreenTarget.y-cameraScreenSmoothed.y;
  cameraScreenSmoothed.x+=dx*alpha;cameraScreenSmoothed.y+=dy*alpha;
  // Sweep every segment of the tracked path so a moving brush removes clods on contact.
  if(now-duckCleaningLastRaycastAt>=18){
   duckCleaningLastRaycastAt=now;
   brushDuckSweepBetween(duckCleaningLastBrushPoint,cameraScreenSmoothed);
  }
  return;
 }
 if(!cameraWorldTarget||!tool)return;
 if(!cameraWorldSmoothed)cameraWorldSmoothed=cameraWorldTarget.clone();
 else cameraWorldSmoothed.lerp(cameraWorldTarget,alpha);
 const x=THREE.MathUtils.clamp(cameraWorldSmoothed.x,-HALF_W+.43,HALF_W-.43),z=THREE.MathUtils.clamp(cameraWorldSmoothed.z,-HALF_D+.43,HALF_D-.43);
 placeLevel1ShovelInsidePit(x,z);
 if(now-cameraLastDigAt>=18){
  cameraLastDigAt=now;
  if(lastPoint){const dx=x-lastPoint.x,dz=z-lastPoint.z,dist=Math.hypot(dx,dz);if(dist>.002){toolYaw=Math.atan2(dx,dz);tool.rotation.y=toolYaw;const n=Math.max(1,Math.ceil(dist/.23)),touched=new Set();for(let i=1;i<=n;i++){const t=i/n;digAt(lastPoint.x+dx*t,lastPoint.z+dz*t,dx/n,dz/n,touched);}}}
  else{digAt(x,z,0,0,new Set());}
  lastPoint={x,z};
 }
}

function animate(now){raf=requestAnimationFrame(animate);if(!renderer)return;if(window.suisuiMobile&&$('levelSelectOverlay')?.classList.contains('show')){lastFrame=now;return}if(window.__suisuiBedCutscenePlaying||document.getElementById('level3SceneOverlay')?.classList.contains('show')){lastFrame=now;return}const dt=Math.min(.04,Math.max(.001,(now-lastFrame)/1000));lastFrame=now;updateAdaptiveRenderQuality(now,dt);const substeps=Math.min(4,Math.max(1,Math.ceil(dt/(1/60))));if(currentLevel===1){if(!duckCleaningMode||debris.length||activePhysicsShards.size||dirtyTerrainColumns.size){for(let i=0;i<substeps;i++)physics(dt/substeps)}}else if(currentLevel===2){ritualUpdateHandPresentation(now);updateRitualScene(dt,now)}updateCameraToolMotion(now,dt);updateDuckCleaningPresentation(now,dt);updatePorcelainArtifactAnimations(now);updateArtifactNextDock();renderer.render(scene,camera);if(viewerRenderer&&viewerScene&&viewerCamera&&$('duckViewer').classList.contains('show'))viewerRenderer.render(viewerScene,viewerCamera)}

// ---------------- Level 2: historical incense ritual ----------------
const RITUAL_LID_GLB_BASE64='assets/models/ritual-lid-glb-base64.glb';

const RITUAL_BOWL_GLB_BASE64 = 'assets/models/ritual-bowl-glb-base64.glb';

async function loadBundledRitualBowlModel(targetGroup){
 if(!targetGroup||targetGroup.userData.bowlModelLoadStarted)return;
 targetGroup.userData.bowlModelLoadStarted=true;
 const makeFallback=()=>{
  // Retain the previous bowl only as a safe fallback if the supplied GLB cannot be decoded.
  const profile=[
   new THREE.Vector2(0,.105),new THREE.Vector2(.12,.105),new THREE.Vector2(.24,.12),
   new THREE.Vector2(.37,.19),new THREE.Vector2(.52,.34),new THREE.Vector2(.67,.56),
   new THREE.Vector2(.78,.82),new THREE.Vector2(.82,.94),new THREE.Vector2(.805,.965),
   new THREE.Vector2(.765,.952),new THREE.Vector2(.735,.88),new THREE.Vector2(.67,.68),
   new THREE.Vector2(.55,.46),new THREE.Vector2(.41,.29),new THREE.Vector2(.26,.205),
   new THREE.Vector2(.12,.19),new THREE.Vector2(0,.19)
  ];
  const material=new THREE.MeshPhysicalMaterial({color:'#e8dfc9',roughness:.19,metalness:0,clearcoat:.48,clearcoatRoughness:.12});
  const fallback=new THREE.Mesh(new THREE.LatheGeometry(profile,96),material);
  fallback.name='FallbackPorcelainIncenseBowl';fallback.scale.setScalar(.84);fallback.castShadow=true;fallback.receiveShadow=true;
  targetGroup.add(fallback);
 };
 if(!loader){console.warn('Level-2 supplied bowl model loader is unavailable.');makeFallback();return;}
 try{
  const binary=await takeModelBytes(RITUAL_BOWL_GLB_BASE64);
  loader.parse(binary,'',gltf=>{
   try{
    const model=gltf&&gltf.scene;
    if(!model)throw new Error('The supplied GLB does not contain a scene root');
    // Keep the previous 180-degree turn and rotate the tabletop bowl body
    // a further 30 degrees to the right around its vertical axis. The lid is a
    // separate sibling group and is not rotated with the bowl.
    model.rotation.y += Math.PI + Math.PI / 6;
    model.updateMatrixWorld(true);
    let bounds=new THREE.Box3().setFromObject(model);
    let size=bounds.getSize(new THREE.Vector3());
    const horizontal=Math.max(size.x,size.z);
    if(!Number.isFinite(horizontal)||horizontal<1e-6)throw new Error('The supplied GLB has invalid dimensions');
    const fitScale=1.36/horizontal; // local-space width; parent scale .74 gives ~1.0 world unit
    model.scale.multiplyScalar(fitScale);
    model.updateMatrixWorld(true);
    bounds=new THREE.Box3().setFromObject(model);
    const centre=bounds.getCenter(new THREE.Vector3());
    model.position.x-=centre.x;
    model.position.y-=bounds.min.y;
    model.position.z-=centre.z;
    model.updateMatrixWorld(true);
    bounds=new THREE.Box3().setFromObject(model);
    model.name='UserSuppliedLevel2IncenseBowl';
    model.traverse(node=>{
     if(node.isMesh){
      node.castShadow=true;node.receiveShadow=true;
      if(Array.isArray(node.material))node.material.forEach(m=>{if(m)m.needsUpdate=true});
      else if(node.material)node.material.needsUpdate=true;
     }
    });
    targetGroup.add(model);
    targetGroup.userData.loadedBowlModel=true;
    // Align the lid, chamber target and incense bed to the imported bowl's real top edge.
    ritualOpeningY=bounds.max.y;
    if(ritualCavityDisk)ritualCavityDisk.position.y=ritualOpeningY-.012+RITUAL_LID_SEAT_OFFSET;
    if(ritualHerbBed)ritualHerbBed.position.y=ritualOpeningY+.035;
    if(ritualLidGroup)ritualLidGroup.position.y=ritualLidBaseY();
    ritualBeakLocal=new THREE.Vector3(0,ritualOpeningY+.12,0);
    if(typeof captureLevel2OpenLidCover==='function'){
     requestAnimationFrame(()=>{
      try{captureLevel2OpenLidCover();updateLevelCoverImages();}
      catch(error){console.warn('Level-2 cover refresh after bowl replacement was deferred:',error);}
     });
    }
   }catch(error){
    console.error('Supplied Level-2 bowl model could not be fitted:',error);
    makeFallback();
   }
  },error=>{
   console.error('Supplied Level-2 bowl GLB parse failed:',error);
   makeFallback();
  });
 }catch(error){
  console.error('Could not load the supplied Level-2 bowl model:',error);
  makeFallback();
 }
}

async function loadBundledRitualLidModel(targetGroup){
 if(!targetGroup||targetGroup.userData.modelLoadStarted)return;
 targetGroup.userData.modelLoadStarted=true;
 if(!loader){console.warn('Ritual lid GLB loader is unavailable.');return;}
 try{
  const binary=await takeModelBytes(RITUAL_LID_GLB_BASE64);
  loader.parse(binary,'',gltf=>{
   const model=gltf.scene;
   if(!model){console.warn('Ritual lid model has no scene.');return;}
   // Keep the model's authored axis/orientation exactly as exported. Only fit its
   // overall size to the bowl opening and centre its lower edge on the lid pivot.
   model.updateMatrixWorld(true);
   let bounds=new THREE.Box3().setFromObject(model);
   const size=bounds.getSize(new THREE.Vector3());
   const horizontal=Math.max(size.x,size.z);
   if(!Number.isFinite(horizontal)||horizontal<1e-6){console.warn('Ritual lid model has invalid dimensions.');return;}
   const fitScale=1.20/horizontal; // About 5.5% smaller than the previous lid size.
   model.scale.multiplyScalar(fitScale);
   model.updateMatrixWorld(true);
   bounds=new THREE.Box3().setFromObject(model);
   const centre=bounds.getCenter(new THREE.Vector3());
   const bottom=bounds.min.y;
   model.position.x-=centre.x;
   model.position.y-=bottom;
   model.position.z-=centre.z;
   // Keep the removable lid's existing 180-degree turn and rotate it
   // a further 30 degrees to the right around its own vertical axis.
   // The bowl body remains at its existing 210-degree orientation.
   model.rotation.y += Math.PI + Math.PI / 6;
   model.updateMatrixWorld(true);
   model.traverse(node=>{
    if(node.isMesh){
     node.castShadow=true;node.receiveShadow=true;
     node.userData.ritualAction='lid';
     if(Array.isArray(node.material))node.material.forEach(m=>{if(m){m.needsUpdate=true}});
     else if(node.material)node.material.needsUpdate=true;
    }
   });
   ritualTag(model,'lid');
   targetGroup.add(model);
   targetGroup.userData.loadedModel=true;
   // The cover is captured after the embedded GLB parser finishes, so the actual
   // custom lid appears in the Level-2 thumbnail instead of an empty open bowl.
   if(typeof captureLevel2OpenLidCover==='function'){
    requestAnimationFrame(()=>{try{captureLevel2OpenLidCover();updateLevelCoverImages();}catch(error){console.warn('Level 2 open-lid cover refresh deferred:',error);}});
   }
  },error=>console.error('Ritual lid GLB parse failed:',error));
 }catch(error){console.error('Could not load bundled ritual lid model:',error)}
}

function ritualBox(parent,geometry,material,x,y,z,opts={}){
 const mesh=new THREE.Mesh(geometry,material);mesh.position.set(x,y,z);if(opts.rotation)mesh.rotation.set(opts.rotation.x||0,opts.rotation.y||0,opts.rotation.z||0);if(opts.scale)mesh.scale.set(opts.scale.x||1,opts.scale.y||1,opts.scale.z||1);mesh.castShadow=opts.castShadow!==false;mesh.receiveShadow=opts.receiveShadow!==false;parent.add(mesh);return mesh;
}
function ritualTag(object,action){object.userData.ritualAction=action;return object}
function ritualCanvasTexture(draw,width=512,height=512){const c=document.createElement('canvas');c.width=width;c.height=height;const ctx=c.getContext('2d');draw(ctx,width,height);const tex=new THREE.CanvasTexture(c);if('colorSpace' in tex&&THREE.SRGBColorSpace)tex.colorSpace=THREE.SRGBColorSpace;else if('encoding' in tex&&THREE.sRGBEncoding)tex.encoding=THREE.sRGBEncoding;tex.anisotropy=Math.min(12,renderer.capabilities.getMaxAnisotropy());tex.needsUpdate=true;return tex}
// Linear-data maps for physically based shading. These are intentionally not marked sRGB.
function ritualDataTexture(draw,width=1024,height=512,repeatX=1,repeatY=1){
 const c=document.createElement('canvas');c.width=width;c.height=height;draw(c.getContext('2d'),width,height);
 const tex=new THREE.CanvasTexture(c);tex.wrapS=tex.wrapT=THREE.RepeatWrapping;tex.repeat.set(repeatX,repeatY);tex.generateMipmaps=true;tex.minFilter=THREE.LinearMipmapLinearFilter;tex.magFilter=THREE.LinearFilter;tex.anisotropy=Math.min(12,renderer.capabilities.getMaxAnisotropy());tex.needsUpdate=true;return tex;
}
function makeRitualWoodRelief(){
 return ritualDataTexture((g,w,h)=>{
  g.fillStyle='#808080';g.fillRect(0,0,w,h);
  // Long, fine grain follows the direction of the boards, with varied density and depth.
  for(let i=0;i<310;i++){
   const y=(i/310)*h+(Math.sin(i*1.73)*5),amp=1+((i*17)%9)*.42,phase=i*1.91,period=38+(i%13)*19;
   g.beginPath();g.moveTo(0,y);for(let x=0;x<=w;x+=6){const yy=y+Math.sin(x/period+phase)*amp+Math.sin(x/(period*.31)+phase*.7)*amp*.22;g.lineTo(x,yy)}
   const v=112+((i*29)%52);g.strokeStyle=`rgb(${v},${v},${v})`;g.globalAlpha=.12+(i%5)*.025;g.lineWidth=.45+(i%4)*.42;g.stroke();
  }
  // Subtle knots and pores provide scale without looking like a noisy filter.
  for(let k=0;k<9;k++){const x=(k*137+83)%w,y=(k*71+42)%h,rx=8+(k%4)*5,ry=2+(k%3)*1.7;for(let j=0;j<4;j++){g.beginPath();g.ellipse(x,y,rx+j*3,ry+j*1.25,(k%3)*.12,0,Math.PI*2);g.strokeStyle=j%2?'#a7a7a7':'#686868';g.globalAlpha=.16;g.lineWidth=1;g.stroke()}}
  for(let i=0;i<2600;i++){const x=Math.random()*w,y=Math.random()*h,r=.35+Math.random()*1.1;g.globalAlpha=.08+Math.random()*.13;g.fillStyle=Math.random()>.5?'#bdbdbd':'#555555';g.beginPath();g.ellipse(x,y,r,r*.42,Math.random()*.2,0,Math.PI*2);g.fill()}g.globalAlpha=1;
 },1024,512,1.65,1);
}
function makeRitualFabricRelief(){
 return ritualDataTexture((g,w,h)=>{
  g.fillStyle='#808080';g.fillRect(0,0,w,h);
  for(let x=0;x<w;x+=4){g.strokeStyle=x%8?'#747474':'#a0a0a0';g.globalAlpha=.48;g.lineWidth=1.5;g.beginPath();g.moveTo(x,0);g.lineTo(x,h);g.stroke()}
  for(let y=0;y<h;y+=4){g.strokeStyle=y%8?'#777777':'#a1a1a1';g.globalAlpha=.45;g.lineWidth=1.5;g.beginPath();g.moveTo(0,y);g.lineTo(w,y);g.stroke()}
  for(let i=0;i<5000;i++){const x=Math.random()*w,y=Math.random()*h;g.globalAlpha=.10+Math.random()*.12;g.strokeStyle=Math.random()>.5?'#b8b8b8':'#565656';g.lineWidth=.5+Math.random();g.beginPath();g.moveTo(x,y);g.lineTo(x+2+Math.random()*5,y+(Math.random()-.5)*1.5);g.stroke()}g.globalAlpha=1;
 },1024,1024,2,2);
}
function makeRitualMetalRelief(){
 return ritualDataTexture((g,w,h)=>{
  g.fillStyle='#858585';g.fillRect(0,0,w,h);
  for(let i=0;i<4200;i++){const x=Math.random()*w,y=Math.random()*h,len=2+Math.random()*34;g.globalAlpha=.09+Math.random()*.20;g.strokeStyle=Math.random()>.5?'#bcbcbc':'#555555';g.lineWidth=.35+Math.random()*.8;g.beginPath();g.moveTo(x,y);g.lineTo(x+len,y+(Math.random()-.5)*1.8);g.stroke()}
  for(let i=0;i<900;i++){const x=Math.random()*w,y=Math.random()*h,r=.3+Math.random()*.8;g.globalAlpha=.08;g.fillStyle=Math.random()>.5?'#c5c5c5':'#4c4c4c';g.beginPath();g.arc(x,y,r,0,Math.PI*2);g.fill()}g.globalAlpha=1;
 },512,512,1,1);
}
function makeRitualCeramicRelief(){
 return ritualDataTexture((g,w,h)=>{
  g.fillStyle='#858585';g.fillRect(0,0,w,h);
  const glow=g.createRadialGradient(w*.48,h*.34,8,w*.48,h*.34,w*.62);glow.addColorStop(0,'rgba(190,190,190,.28)');glow.addColorStop(1,'rgba(85,85,85,.05)');g.fillStyle=glow;g.fillRect(0,0,w,h);
  for(let i=0;i<3200;i++){const x=Math.random()*w,y=Math.random()*h,r=.25+Math.random()*.8;g.globalAlpha=.025+Math.random()*.055;g.fillStyle=Math.random()>.5?'#bdbdbd':'#525252';g.beginPath();g.arc(x,y,r,0,Math.PI*2);g.fill()}g.globalAlpha=1;
 },512,512,1,1);
}
function makeRitualReflectionMap(){
 const reflection=ritualCanvasTexture((g,w,h)=>{
  const sky=g.createLinearGradient(0,0,0,h);sky.addColorStop(0,'#343a3b');sky.addColorStop(.34,'#77766d');sky.addColorStop(.58,'#c8b99a');sky.addColorStop(1,'#4c4033');g.fillStyle=sky;g.fillRect(0,0,w,h);
  // Soft paper-window bands and warm lantern glows create believable broad reflections.
  for(const x of [w*.19,w*.50,w*.81]){
   const grad=g.createLinearGradient(x-34,0,x+34,0);grad.addColorStop(0,'rgba(255,236,194,0)');grad.addColorStop(.5,'rgba(255,239,207,.78)');grad.addColorStop(1,'rgba(255,236,194,0)');g.fillStyle=grad;g.fillRect(x-42,h*.22,84,h*.40);
   g.fillStyle='rgba(65,48,31,.48)';g.fillRect(x-3,h*.20,6,h*.44);
  }
  for(const [x,y,r] of [[w*.08,h*.43,22],[w*.92,h*.43,22],[w*.32,h*.17,11],[w*.68,h*.17,11]]){const halo=g.createRadialGradient(x,y,1,x,y,r);halo.addColorStop(0,'rgba(255,211,144,.78)');halo.addColorStop(1,'rgba(255,211,144,0)');g.fillStyle=halo;g.fillRect(x-r,y-r,r*2,r*2)}
  const lower=g.createLinearGradient(0,h*.68,0,h);lower.addColorStop(0,'rgba(25,19,14,0)');lower.addColorStop(1,'rgba(20,15,11,.68)');g.fillStyle=lower;g.fillRect(0,h*.68,w,h*.32);
 },1024,512);
 reflection.mapping=THREE.EquirectangularReflectionMapping;reflection.needsUpdate=true;return reflection;
}
function ritualSmokeMap(){if(ritualSmokeTexture)return ritualSmokeTexture;ritualSmokeTexture=ritualCanvasTexture((ctx,w,h)=>{ctx.clearRect(0,0,w,h);const g=ctx.createRadialGradient(w*.5,h*.5,2,w*.5,h*.5,w*.47);g.addColorStop(0,'rgba(245,239,226,.62)');g.addColorStop(.22,'rgba(224,217,203,.42)');g.addColorStop(.52,'rgba(190,184,170,.19)');g.addColorStop(1,'rgba(160,151,136,0)');ctx.fillStyle=g;ctx.fillRect(0,0,w,h);ctx.globalAlpha=.14;ctx.strokeStyle='#eee4d0';ctx.lineWidth=11;for(let i=0;i<7;i++){ctx.beginPath();ctx.moveTo(70+i*54,340-Math.random()*30);ctx.bezierCurveTo(120+i*38,210,80+i*52,155,190+i*27,40);ctx.stroke()}ctx.globalAlpha=1},256,256);return ritualSmokeTexture}
function makeRitualRoom(){
 roomRoot=new THREE.Group();roomRoot.name='SuisuiIncenseChamber';scene.add(roomRoot);ritualSmokeParticles=[];ritualSpiceMeshes=[];ritualSpiceHomes=[];ritualSpiceFlights=[];ritualIncenseFlight=null;ritualSmokeSpawnTimer=0;ritualCompletionTimer=0;
 const woodTex=makeWoodGrainTexture(),wovenTex=makeWovenTexture();
 const woodRelief=makeRitualWoodRelief(),fabricRelief=makeRitualFabricRelief(),ceramicRelief=makeRitualCeramicRelief(),metalRelief=makeRitualMetalRelief(),roomReflection=makeRitualReflectionMap();
 const wood=new THREE.MeshStandardMaterial({map:woodTex,bumpMap:woodRelief,bumpScale:.032,roughnessMap:woodRelief,color:'#765338',roughness:.72,envMap:roomReflection,envMapIntensity:.28});
 const darkWood=new THREE.MeshStandardMaterial({map:woodTex,bumpMap:woodRelief,bumpScale:.024,roughnessMap:woodRelief,color:'#4c3020',roughness:.78,envMap:roomReflection,envMapIntensity:.22});
 const floorMat=new THREE.MeshStandardMaterial({map:woodTex,bumpMap:woodRelief,bumpScale:.038,roughnessMap:woodRelief,color:'#5f432d',roughness:.84,envMap:roomReflection,envMapIntensity:.16});
 const paper=new THREE.MeshStandardMaterial({color:'#d8c6a3',roughness:.94,side:THREE.DoubleSide,envMap:roomReflection,envMapIntensity:.08});
 const gold=new THREE.MeshStandardMaterial({color:'#ad874e',metalness:.72,roughness:.30,envMap:roomReflection,envMapIntensity:.62});
 const bronze=new THREE.MeshStandardMaterial({color:'#6e5a3c',metalness:.78,roughness:.32,envMap:roomReflection,envMapIntensity:.55});
 const celadon=new THREE.MeshPhysicalMaterial({color:'#819b91',roughness:.20,metalness:0,clearcoat:.62,clearcoatRoughness:.15,bumpMap:ceramicRelief,bumpScale:.0025,envMap:roomReflection,envMapIntensity:.72});
 const creamCeramic=new THREE.MeshPhysicalMaterial({color:'#e2d3b4',roughness:.22,metalness:0,clearcoat:.58,clearcoatRoughness:.17,bumpMap:ceramicRelief,bumpScale:.002,envMap:roomReflection,envMapIntensity:.66});
 const shadowCeramic=new THREE.MeshStandardMaterial({color:'#2c2117',roughness:.9,envMap:roomReflection,envMapIntensity:.10});
 const fabric=new THREE.MeshStandardMaterial({map:wovenTex,bumpMap:fabricRelief,bumpScale:.022,roughnessMap:fabricRelief,color:'#9a7650',roughness:.94,side:THREE.DoubleSide,envMap:roomReflection,envMapIntensity:.10});
 const paperLight=new THREE.MeshStandardMaterial({color:'#e8d9b9',emissive:'#5a4930',emissiveIntensity:.095,roughness:.97,side:THREE.DoubleSide,envMap:roomReflection,envMapIntensity:.10});
 const windowPaperTex=ritualCanvasTexture((ctx,w,h)=>{
  const wash=ctx.createLinearGradient(0,0,w,h);wash.addColorStop(0,'#e9dfc8');wash.addColorStop(.52,'#d9c9a8');wash.addColorStop(1,'#eee4d0');ctx.fillStyle=wash;ctx.fillRect(0,0,w,h);
  for(let i=0;i<1800;i++){const x=(i*73.17)%w,y=(i*191.73)%h;ctx.globalAlpha=.025+(i%5)*.008;ctx.strokeStyle=i%2?'#fff8e9':'#806c4e';ctx.lineWidth=.45+(i%3)*.25;ctx.beginPath();ctx.moveTo(x,y);ctx.lineTo(x+4+(i%11),y+(i%3)-1);ctx.stroke()}ctx.globalAlpha=1;
 },512,512);
 paperLight.map=windowPaperTex;paperLight.bumpMap=windowPaperTex;paperLight.bumpScale=.006;paperLight.needsUpdate=true;
 const iron=new THREE.MeshStandardMaterial({map:makeScratchedMetalTexture(),bumpMap:metalRelief,bumpScale:.003,roughnessMap:metalRelief,color:'#464842',metalness:.76,roughness:.31,envMap:roomReflection,envMapIntensity:.58});
 ritualRoomMaterials={wood,darkWood,floorMat,paper,gold,bronze,celadon,creamCeramic,shadowCeramic,fabric,paperLight,iron};
 // Floorboards and a raised timber room, built as separate pieces so seams and shadows remain visible.
 ritualBox(roomRoot,new THREE.BoxGeometry(12.1,.22,9.0),darkWood,0,-.13,0,{receiveShadow:true});
 for(let i=0;i<17;i++){
  const x=-5.65+i*.706;
  ritualBox(roomRoot,new THREE.BoxGeometry(.675,.045,8.72),floorMat,x,.005,0,{receiveShadow:true});
 }
 // Three enclosing walls, with a low dark wood wainscot and horizontal trim.
 ritualBox(roomRoot,new THREE.BoxGeometry(12.2,5.8,.24),darkWood,0,2.78,-4.48);
 ritualBox(roomRoot,new THREE.BoxGeometry(.24,5.8,9.0),darkWood,-6.03,2.78,0);
 ritualBox(roomRoot,new THREE.BoxGeometry(.24,5.8,9.0),darkWood,6.03,2.78,0);
 ritualBox(roomRoot,new THREE.BoxGeometry(12.0,1.00,.08),wood,0,.57,-4.30);
 ritualBox(roomRoot,new THREE.BoxGeometry(12.0,.12,.10),gold,0,1.12,-4.28);
 ritualBox(roomRoot,new THREE.BoxGeometry(12.0,.14,.10),wood,0,1.22,-4.28);
 ritualBox(roomRoot,new THREE.BoxGeometry(12.0,.12,.12),wood,0,5.42,-4.28);
 // Heavy ceiling beams and front pillars frame the open view like a small traditional study.
 for(const x of [-5.65,-3.8,0,3.8,5.65])ritualBox(roomRoot,new THREE.BoxGeometry(.19,.20,9.0),wood,x,5.25,0);
 // Cross rafters and small beam joints make the open ceiling structure feel complete.
 for(const z of [-3.25,-1.1,1.05,3.2]){
  ritualBox(roomRoot,new THREE.BoxGeometry(11.65,.16,.19),wood,0,5.39,z);
  for(const x of [-5.55,-3.8,0,3.8,5.55])ritualBox(roomRoot,new THREE.BoxGeometry(.28,.19,.27),darkWood,x,5.37,z,{castShadow:false});
 }
 for(const x of [-5.55,5.55]){ritualBox(roomRoot,new THREE.BoxGeometry(.34,5.25,.34),wood,x,2.58,1.55);ritualBox(roomRoot,new THREE.BoxGeometry(.50,.15,.50),gold,x,5.10,1.55);ritualBox(roomRoot,new THREE.BoxGeometry(.44,.16,.44),darkWood,x,.14,1.55)}
 ritualBox(roomRoot,new THREE.BoxGeometry(11.6,.22,.32),wood,0,5.05,-4.04);
 // Recessed lower panels on the side walls add depth without competing with the table.
 for(const side of [-1,1]){
  for(const z of [-3.15,-1.55,.05,1.65,3.25]){
   ritualBox(roomRoot,new THREE.BoxGeometry(.045,.78,1.36),wood,side*5.875,.62,z,{castShadow:false});
   ritualBox(roomRoot,new THREE.BoxGeometry(.052,.035,1.42),gold,side*5.84,1.03,z,{castShadow:false,receiveShadow:false});
  }
 }
 // Paper lattice windows to either side of the central calligraphy scroll.
 function addWindow(wx){
  const wz=-4.325,ww=1.72,wh=2.24,wy=3.36;
  ritualBox(roomRoot,new THREE.BoxGeometry(ww,wh,.045),paperLight,wx,wy,wz,{castShadow:false,receiveShadow:true});
  for(const x of [wx-ww/2,wx,wx+ww/2])ritualBox(roomRoot,new THREE.BoxGeometry(.075,wh+.12,.11),wood,x,wy,wz+.025);
  for(const y of [wy-wh/2,wy,wy+wh/2])ritualBox(roomRoot,new THREE.BoxGeometry(ww+.12,.075,.11),wood,wx,y,wz+.025);
  for(let i=1;i<=3;i++)ritualBox(roomRoot,new THREE.BoxGeometry(.035,wh,.09),darkWood,wx-ww/2+i*ww/4,wy,wz+.055);
  for(let i=1;i<=4;i++)ritualBox(roomRoot,new THREE.BoxGeometry(ww,.032,.09),darkWood,wx,wy-wh/2+i*wh/5,wz+.055);
 }
 addWindow(-3.55);addWindow(3.55);
 // Hanging calligraphy scroll: the room's focal ornament, kept muted rather than brightly coloured.
 const scrollTex=ritualCanvasTexture((ctx,w,h)=>{
  // A restrained hand-painted shanshui scroll on warm xuan paper.
  const paper=ctx.createLinearGradient(0,0,w,h);
  paper.addColorStop(0,'#eee4cf');paper.addColorStop(.52,'#e5d8bd');paper.addColorStop(1,'#d8c7a7');
  ctx.fillStyle=paper;ctx.fillRect(0,0,w,h);
  // Fine paper fibres and softly mottled ink absorption.
  for(let i=0;i<950;i++){
    const x=(i*73.17)%w,y=(i*137.31)%h;
    ctx.strokeStyle=i%3?'rgba(103,83,57,.055)':'rgba(255,250,230,.16)';
    ctx.lineWidth=.45+(i%4)*.22;ctx.beginPath();ctx.moveTo(x,y);ctx.lineTo(x+2+(i%9),y+((i%5)-2)*.35);ctx.stroke();
  }
  ctx.save();ctx.beginPath();ctx.rect(38,38,w-76,h-76);ctx.clip();
  const sky=ctx.createLinearGradient(0,45,0,h*.70);sky.addColorStop(0,'rgba(237,229,208,.20)');sky.addColorStop(1,'rgba(195,195,172,.28)');ctx.fillStyle=sky;ctx.fillRect(38,38,w-76,h-76);
  // Distant peaks: pale, broken silhouettes with generous mist between them.
  function ridge(points,fill,stroke,alpha=1){
    ctx.save();ctx.globalAlpha=alpha;ctx.beginPath();ctx.moveTo(points[0][0],h-72);
    ctx.lineTo(points[0][0],points[0][1]);
    for(let i=1;i<points.length;i++)ctx.quadraticCurveTo(points[i-1][0]+(points[i][0]-points[i-1][0])*.58,points[i-1][1]+(points[i][1]-points[i-1][1])*.34,points[i][0],points[i][1]);
    ctx.lineTo(points[points.length-1][0],h-72);ctx.closePath();ctx.fillStyle=fill;ctx.fill();
    if(stroke){ctx.beginPath();ctx.moveTo(points[0][0],points[0][1]);for(let i=1;i<points.length;i++)ctx.quadraticCurveTo(points[i-1][0]+(points[i][0]-points[i-1][0])*.58,points[i-1][1]+(points[i][1]-points[i-1][1])*.34,points[i][0],points[i][1]);ctx.strokeStyle=stroke;ctx.lineWidth=1.5;ctx.stroke();}
    ctx.restore();
  }
  ridge([[38,238],[82,166],[112,192],[160,118],[192,172],[238,139],[275,197],[320,145],[360,188],[405,130],[474,224]],'#bdc2b1','#879184',.65);
  ridge([[38,298],[86,225],[119,249],[166,184],[204,230],[248,194],[285,250],[326,205],[370,246],[430,187],[474,267]],'#a8b19f','#778477',.64);
  // Soft atmospheric ink washes across the valleys.
  for(const m of [[45,278,425,26],[80,333,370,20],[54,390,420,15]]){
    const g=ctx.createLinearGradient(0,m[1],0,m[1]+m[3]);g.addColorStop(0,'rgba(239,233,215,0)');g.addColorStop(.48,'rgba(241,235,218,.72)');g.addColorStop(1,'rgba(226,220,201,0)');
    ctx.fillStyle=g;ctx.fillRect(m[0],m[1],m[2],m[3]);
  }
  // Middle-distance slopes, darker and more defined than the far ridges.
  ridge([[38,388],[74,325],[111,348],[147,282],[184,329],[220,294],[254,343],[296,286],[330,327],[372,270],[415,325],[474,296]],'#899486','#68756a',.80);
  ridge([[38,454],[78,383],[116,410],[154,348],[192,397],[232,358],[268,411],[306,354],[347,390],[390,340],[430,386],[474,357]],'#68796d','#4f6258',.84);
  // Foreground cliffs frame the water without closing the central valley.
  ctx.beginPath();ctx.moveTo(38,493);ctx.quadraticCurveTo(61,438,97,430);ctx.quadraticCurveTo(112,406,132,423);ctx.quadraticCurveTo(145,448,166,467);ctx.lineTo(182,h-72);ctx.lineTo(38,h-72);ctx.closePath();ctx.fillStyle='#53675b';ctx.fill();
  ctx.beginPath();ctx.moveTo(474,468);ctx.quadraticCurveTo(439,417,414,426);ctx.quadraticCurveTo(397,397,377,420);ctx.quadraticCurveTo(359,445,344,469);ctx.lineTo(332,h-72);ctx.lineTo(474,h-72);ctx.closePath();ctx.fillStyle='#4c6156';ctx.fill();
  // Rock contours in dry-brush strokes.
  ctx.lineCap='round';ctx.lineWidth=1.3;ctx.strokeStyle='rgba(220,218,195,.58)';
  for(let i=0;i<9;i++){ctx.beginPath();ctx.moveTo(49+i*9,463+i*2);ctx.quadraticCurveTo(83+i*5,444+i*2,111+i*3,451+i*2);ctx.stroke();}
  for(let i=0;i<8;i++){ctx.beginPath();ctx.moveTo(389+i*8,451+i*2);ctx.quadraticCurveTo(422+i*4,433+i*2,461+i,449+i*2);ctx.stroke();}
  // Winding river: pale mineral-blue wash with a narrow reflected highlight.
  ctx.beginPath();ctx.moveTo(264,h-72);ctx.bezierCurveTo(246,566,335,535,320,495);ctx.bezierCurveTo(306,462,250,463,255,431);ctx.bezierCurveTo(260,402,324,396,337,366);ctx.bezierCurveTo(347,344,322,331,302,316);
  ctx.strokeStyle='rgba(119,151,151,.42)';ctx.lineWidth=38;ctx.stroke();
  ctx.beginPath();ctx.moveTo(264,h-72);ctx.bezierCurveTo(246,566,335,535,320,495);ctx.bezierCurveTo(306,462,250,463,255,431);ctx.bezierCurveTo(260,402,324,396,337,366);ctx.bezierCurveTo(347,344,322,331,302,316);
  ctx.strokeStyle='rgba(219,224,207,.92)';ctx.lineWidth=17;ctx.stroke();
  ctx.beginPath();ctx.moveTo(264,h-72);ctx.bezierCurveTo(246,566,335,535,320,495);ctx.bezierCurveTo(306,462,250,463,255,431);ctx.bezierCurveTo(260,402,324,396,337,366);ctx.bezierCurveTo(347,344,322,331,302,316);
  ctx.strokeStyle='rgba(250,243,222,.72)';ctx.lineWidth=2.2;ctx.stroke();
  // Fine horizontal ripples where the stream widens in the foreground.
  ctx.strokeStyle='rgba(104,137,137,.36)';ctx.lineWidth=1;
  for(let i=0;i<7;i++){const y=530+i*13;ctx.beginPath();ctx.moveTo(236-i*3,y);ctx.quadraticCurveTo(276,y-5,310+i*3,y+1);ctx.stroke();}
  // Small waterside pavilion, deliberately a quiet scale marker.
  ctx.save();ctx.translate(365,407);ctx.strokeStyle='#4f5e50';ctx.fillStyle='rgba(91,105,85,.72)';ctx.lineWidth=3;
  ctx.beginPath();ctx.moveTo(-21,0);ctx.lineTo(20,0);ctx.moveTo(-15,0);ctx.lineTo(-15,31);ctx.moveTo(14,0);ctx.lineTo(14,31);ctx.moveTo(-18,31);ctx.lineTo(18,31);ctx.stroke();
  ctx.beginPath();ctx.moveTo(-34,0);ctx.quadraticCurveTo(-23,-13,-9,-21);ctx.quadraticCurveTo(0,-28,9,-21);ctx.quadraticCurveTo(24,-13,34,0);ctx.quadraticCurveTo(12,-5,0,-13);ctx.quadraticCurveTo(-15,-5,-34,0);ctx.closePath();ctx.fill();ctx.stroke();
  ctx.restore();
  // Two old pines, with curved trunks and sparse brush-like needles.
  function pine(x,y,s,flip=1){
    ctx.save();ctx.translate(x,y);ctx.scale(s*flip,s);ctx.strokeStyle='#344b40';ctx.lineCap='round';
    ctx.lineWidth=3.2;ctx.beginPath();ctx.moveTo(0,0);ctx.quadraticCurveTo(-9,-28,2,-70);ctx.stroke();
    for(let i=0;i<5;i++){
      const yy=-18-i*10,dir=i%2?1:-1;ctx.lineWidth=2.1-i*.16;ctx.beginPath();ctx.moveTo(-2,yy);ctx.quadraticCurveTo(dir*10,yy-7,dir*23,yy-14);ctx.stroke();
      ctx.lineWidth=1.5;for(let k=0;k<5;k++){const tx=dir*(8+k*3.4),ty=yy-6-k*1.3;ctx.beginPath();ctx.moveTo(tx,ty);ctx.lineTo(tx+dir*5,ty-5);ctx.stroke();ctx.beginPath();ctx.moveTo(tx,ty);ctx.lineTo(tx-dir*3,ty-5);ctx.stroke();}
    }
    ctx.restore();
  }
  pine(82,468,1.05,1);pine(430,452,.72,-1);
  // A few small ink accents and distant birds, kept understated.
  ctx.strokeStyle='rgba(57,70,59,.56)';ctx.lineWidth=1.5;
  for(const b of [[187,259],[207,250],[225,265]]){ctx.beginPath();ctx.moveTo(b[0]-7,b[1]+3);ctx.quadraticCurveTo(b[0],b[1]-3,b[0]+7,b[1]+3);ctx.stroke();}
  ctx.restore();
  // Vertical seal-script title and a vermilion collector's seal, like a hand scroll.
  ctx.save();ctx.fillStyle='rgba(65,53,39,.86)';ctx.font='bold 23px serif';ctx.textAlign='center';ctx.textBaseline='middle';
  ctx.font='bold 19px sans-serif';['Clear','Mountains','&','Water'].forEach((word,i)=>ctx.fillText(word,430,112+i*31));
  ctx.strokeStyle='#a34b37';ctx.lineWidth=2.2;ctx.strokeRect(405,260,50,42);ctx.fillStyle='#a34b37';ctx.font='bold 10px sans-serif';ctx.fillText('MTN',430,273);ctx.fillText('WATER',430,290);
  ctx.restore();
  // A restrained double border with tiny corner keys.
  ctx.strokeStyle='#856744';ctx.lineWidth=8;ctx.strokeRect(12,12,w-24,h-24);
  ctx.strokeStyle='rgba(179,145,91,.88)';ctx.lineWidth=2;ctx.strokeRect(26,26,w-52,h-52);
  ctx.strokeStyle='rgba(109,83,53,.68)';ctx.lineWidth=1.4;
  for(const [x,y,dx,dy] of [[34,34,1,1],[w-34,34,-1,1],[34,h-34,1,-1],[w-34,h-34,-1,-1]]){
    ctx.beginPath();ctx.moveTo(x,y+dy*18);ctx.lineTo(x,y);ctx.lineTo(x+dx*18,y);ctx.stroke();
  }
},512,700);ritualScrollTexture=scrollTex;
 ritualBox(roomRoot,new THREE.BoxGeometry(1.5,2.24,.08),wood,0,3.48,-4.18);
 const scroll=new THREE.Mesh(new THREE.PlaneGeometry(1.34,2.06),new THREE.MeshBasicMaterial({map:scrollTex,side:THREE.DoubleSide}));scroll.position.set(0,3.48,-4.125);roomRoot.add(scroll);
 // Side wall hanging, shelves, old books, ceramic vase and folded cloth add a lived-in atmosphere.
 ritualBox(roomRoot,new THREE.BoxGeometry(.11,1.65,.07),gold,-5.86,3.24,-.75);ritualBox(roomRoot,new THREE.BoxGeometry(.11,1.65,.07),gold,5.86,3.24,-.75);
 const sidePictureTex=ritualCanvasTexture((ctx,w,h)=>{ctx.fillStyle='#c3ad86';ctx.fillRect(0,0,w,h);ctx.fillStyle='#5c624a';ctx.beginPath();ctx.moveTo(0,h*.82);ctx.quadraticCurveTo(w*.42,h*.25,w,h*.65);ctx.lineTo(w,h);ctx.lineTo(0,h);ctx.fill();ctx.strokeStyle='#8a603b';ctx.lineWidth=8;ctx.strokeRect(6,6,w-12,h-12)},256,384);
 for(const x of [-5.80,5.80]){const p=new THREE.Mesh(new THREE.PlaneGeometry(.78,1.25),new THREE.MeshBasicMaterial({map:sidePictureTex,side:THREE.DoubleSide}));p.position.set(x,3.25,-.72);p.rotation.y=x<0?Math.PI/2:-Math.PI/2;roomRoot.add(p)}
 // The former one-sided book shelf and vase are cleared. The left side keeps a
 // larger closed antique cabinet; the right side becomes an enlarged open display cabinet.
 function addClosedAncientCabinet(x,label){
  const cabinet=new THREE.Group();cabinet.name=label;cabinet.position.set(x,0,-3.86);roomRoot.add(cabinet);
  // Enlarged traditional carcass with a broad plinth, deep top and flush back.
  ritualBox(cabinet,new THREE.BoxGeometry(1.18,1.82,.76),darkWood,0,1.13,0);
  for(const sx of [-.65,.65])ritualBox(cabinet,new THREE.BoxGeometry(.12,1.92,1.02),wood,sx,1.16,0);
  ritualBox(cabinet,new THREE.BoxGeometry(1.24,1.82,.055),darkWood,0,1.15,-.475);
  ritualBox(cabinet,new THREE.BoxGeometry(1.46,.18,1.08),darkWood,0,.09,0);
  ritualBox(cabinet,new THREE.BoxGeometry(1.44,.10,1.00),wood,0,.23,0);
  ritualBox(cabinet,new THREE.BoxGeometry(1.46,.13,1.10),wood,0,2.16,0);
  ritualBox(cabinet,new THREE.BoxGeometry(1.42,.055,1.00),darkWood,0,2.25,0);
  // Two recessed door leaves with understated brass framing and ring pulls.
  for(const sx of [-.30,.30]){
   ritualBox(cabinet,new THREE.BoxGeometry(.565,1.68,.06),wood,sx,1.17,.515);
   ritualBox(cabinet,new THREE.BoxGeometry(.445,.79,.018),darkWood,sx,1.50,.55);
   ritualBox(cabinet,new THREE.BoxGeometry(.445,.51,.018),darkWood,sx,.83,.55);
   for(const rx of [-.231,.231])ritualBox(cabinet,new THREE.BoxGeometry(.018,.83,.018),gold,sx+rx,1.50,.562,{castShadow:false,receiveShadow:false});
   for(const ry of [-.405,.405])ritualBox(cabinet,new THREE.BoxGeometry(.46,.018,.018),gold,sx,1.50+ry,.562,{castShadow:false,receiveShadow:false});
   for(const rx of [-.231,.231])ritualBox(cabinet,new THREE.BoxGeometry(.018,.55,.018),gold,sx+rx,.83,.562,{castShadow:false,receiveShadow:false});
   for(const ry of [-.265,.265])ritualBox(cabinet,new THREE.BoxGeometry(.46,.018,.018),gold,sx,.83+ry,.562,{castShadow:false,receiveShadow:false});
  }
  ritualBox(cabinet,new THREE.BoxGeometry(.035,1.72,.045),darkWood,0,1.16,.57);
  for(const sx of [-.055,.055]){
   ritualBox(cabinet,new THREE.CylinderGeometry(.038,.038,.018,20),gold,sx,1.18,.605,{rotation:{x:Math.PI/2},castShadow:false,receiveShadow:false});
   ritualBox(cabinet,new THREE.TorusGeometry(.047,.010,8,24),gold,sx,1.13,.625,{castShadow:false,receiveShadow:false});
  }
  ritualBox(cabinet,new THREE.BoxGeometry(1.12,.08,.035),gold,0,.36,.55,{castShadow:false,receiveShadow:false});
  for(const sx of [-.63,.63])ritualBox(cabinet,new THREE.BoxGeometry(.08,.16,.10),darkWood,sx,2.08,.02);
  return cabinet;
 }
 function addOpenPorcelainCabinet(x,label){
  const cabinet=new THREE.Group();cabinet.name=label;cabinet.position.set(x,0,-3.86);roomRoot.add(cabinet);
  // A broad, low Chinese display sideboard: wide horizontal silhouette, open front,
  // two generous display tiers and a continuous dark-wood back panel.
  ritualBox(cabinet,new THREE.BoxGeometry(2.12,1.22,.055),darkWood,0,.72,-.475);
  for(const sx of [-1.04,1.04]){
   ritualBox(cabinet,new THREE.BoxGeometry(.13,1.34,1.02),wood,sx,.73,0);
   // Open front stiles keep the traditional framed-cabinet character without doors.
   ritualBox(cabinet,new THREE.BoxGeometry(.075,1.24,.10),darkWood,sx,.72,.47);
   ritualBox(cabinet,new THREE.BoxGeometry(.055,1.14,.045),gold,sx,.73,.528,{castShadow:false,receiveShadow:false});
  }
  // Low plinth and broad lower display deck.
  ritualBox(cabinet,new THREE.BoxGeometry(2.28,.18,1.08),darkWood,0,.09,0);
  ritualBox(cabinet,new THREE.BoxGeometry(2.20,.12,.92),wood,0,.32,0);
  ritualBox(cabinet,new THREE.BoxGeometry(2.16,.035,.88),darkWood,0,.245,0,{castShadow:false,receiveShadow:false});
  // One wide middle shelf creates two accessible display levels.
  ritualBox(cabinet,new THREE.BoxGeometry(2.12,.11,.92),wood,0,.84,0,{receiveShadow:true});
  ritualBox(cabinet,new THREE.BoxGeometry(2.08,.035,.88),darkWood,0,.765,0,{castShadow:false,receiveShadow:false});
  for(const sx of [-.94,.94])ritualBox(cabinet,new THREE.BoxGeometry(.12,.16,.16),darkWood,sx,.69,-.34);
  // Thick overhanging top gives the low cabinet a finished antique silhouette.
  ritualBox(cabinet,new THREE.BoxGeometry(2.30,.14,1.10),wood,0,1.42,0);
  ritualBox(cabinet,new THREE.BoxGeometry(2.24,.055,.98),darkWood,0,1.517,0);
  // Restrained brass line and carved apron detail.
  ritualBox(cabinet,new THREE.BoxGeometry(1.92,.055,.035),gold,0,.44,.48,{castShadow:false,receiveShadow:false});
  ritualBox(cabinet,new THREE.BoxGeometry(1.82,.075,.045),darkWood,0,.20,.49);
  for(const sx of [-1.02,1.02]){
   ritualBox(cabinet,new THREE.BoxGeometry(.13,.13,.12),darkWood,sx,1.34,.02);
   ritualBox(cabinet,new THREE.BoxGeometry(.10,.09,.035),gold,sx,1.34,.51,{castShadow:false,receiveShadow:false});
  }
  return cabinet;
 }
 const leftArtifactCabinet=addClosedAncientCabinet(-5.17,'Enlarged traditional Chinese cabinet · left · closed doors');
 const rightArtifactCabinet=addOpenPorcelainCabinet(4.72,'Low, wide traditional Chinese display sideboard · right · open shelves');
 // Display the same five imported GLB finds from Level 1 in the open cabinet on the right.
 // These are clones of the exact source meshes and materials used by the dig collectibles.
 function placePorcelainFindsOnOpenCabinet(cabinet,placements){
  for(const spec of placements){
   const artifact=porcelainArtifacts.find(item=>item.id===spec.id);
   if(!artifact?.mesh)continue;
   const display=artifact.mesh.clone(true);
   display.name=`Level2_OpenCabinetDisplay_${artifact.id}`;
   display.visible=true;
   const base=artifact.baseScale||.82,vertical=artifact.scaleY||1,factor=spec.factor||.42;
   display.scale.set(base*factor,base*vertical*factor,base*factor);
   display.rotation.set(0,spec.yaw||0,0);
   display.position.set(spec.x||0,0,spec.z||0);
   display.traverse(node=>{if(node.isMesh){node.castShadow=true;node.receiveShadow=true}});
   cabinet.add(display);
   cabinet.updateMatrixWorld(true);display.updateMatrixWorld(true);
   const bounds=new THREE.Box3().setFromObject(display);
   display.position.y+=(spec.shelfTopY||.43)-bounds.min.y+.012;
   display.updateMatrixWorld(true);
  }
 }
 // Five finds are arranged in two tiers on the low, wide display cabinet: three above and two below.
 placePorcelainFindsOnOpenCabinet(rightArtifactCabinet,[
  // Three vessels sit across the upper tier; two larger pieces occupy the lower tier.
  {id:'chenghuaTripod',x:-.72,shelfTopY:.90,factor:.37,yaw:-.18},
  {id:'yongleWaterdrop',x:0,shelfTopY:.90,factor:.32,yaw:.12},
  {id:'zhengdeBowl',x:.72,shelfTopY:.90,factor:.32,yaw:.22},
  {id:'chenghuaGreenBox',x:-.55,shelfTopY:.38,factor:.36,yaw:-.16},
  {id:'xuandePeacockCup',x:.55,shelfTopY:.38,factor:.34,yaw:.10}
 ]);
 // Lanterns with warm paper shades, dark frames and local light spill.
 for(const x of [-4.65,4.65]){
  ritualBox(roomRoot,new THREE.CylinderGeometry(.012,.016,.55,12),darkWood,x,4.38,-2.05);
  ritualBox(roomRoot,new THREE.BoxGeometry(.48,.06,.48),darkWood,x,4.10,-2.05);
  ritualBox(roomRoot,new THREE.BoxGeometry(.40,.56,.40),paperLight,x,3.78,-2.05,{castShadow:false});
  for(const dx of [-.22,.22])ritualBox(roomRoot,new THREE.BoxGeometry(.035,.62,.035),wood,x+dx,3.78,-2.05);
  for(const dz of [-.22,.22])ritualBox(roomRoot,new THREE.BoxGeometry(.035,.62,.035),wood,x,3.78,-2.05+dz);
  ritualBox(roomRoot,new THREE.BoxGeometry(.48,.055,.48),wood,x,3.48,-2.05);
  const light=new THREE.PointLight(0xffc987,.25,4.8,2);light.position.set(x,3.78,-1.72);roomRoot.add(light);
 }
 // Keep the floor area open and uncluttered; the former side stool, tea set and floor mat are removed.
 // The floor plant on the left side has been removed to keep the walking area clear.
 // Main tea/incense table: thick top, edge mouldings, aprons and four square timber legs.
 const tableX=0,tableZ=.05,topY=RITUAL_TABLE_TOP-.09;
 ritualBox(roomRoot,new THREE.BoxGeometry(5.35,.18,2.45),wood,tableX,topY,tableZ,{receiveShadow:true});
 ritualBox(roomRoot,new THREE.BoxGeometry(5.40,.055,2.49),darkWood,tableX,topY-.065,tableZ,{receiveShadow:true});
 // Fine stepped moulding catches a narrow highlight along the hand-finished table edge.
 ritualBox(roomRoot,new THREE.BoxGeometry(5.36,.018,2.46),gold,tableX,topY-.095,tableZ,{castShadow:false,receiveShadow:false});
 ritualBox(roomRoot,new THREE.BoxGeometry(5.28,.025,2.39),wood,tableX,topY-.112,tableZ,{castShadow:false,receiveShadow:false});
 ritualBox(roomRoot,new THREE.BoxGeometry(5.15,.045,.055),gold,tableX,RITUAL_TABLE_TOP-.13,tableZ-1.20,{castShadow:false});
 ritualBox(roomRoot,new THREE.BoxGeometry(5.15,.045,.055),gold,tableX,RITUAL_TABLE_TOP-.13,tableZ+1.20,{castShadow:false});
 for(const x of [-2.22,2.22])for(const z of [-.88,.98]){
  ritualBox(roomRoot,new THREE.BoxGeometry(.20,1.16,.20),darkWood,x,.65,z);
  ritualBox(roomRoot,new THREE.BoxGeometry(.29,.10,.29),wood,x,.12,z);
 }
 for(const z of [-.90,.99])ritualBox(roomRoot,new THREE.BoxGeometry(4.50,.24,.12),darkWood,0,.96,z);
 for(const x of [-2.20,2.20])ritualBox(roomRoot,new THREE.BoxGeometry(.12,.24,1.86),darkWood,x,.96,.045);
 // The woven runner, stitched edge and small brass corner pins make the tabletop readable in perspective.
 ritualBox(roomRoot,new THREE.BoxGeometry(3.70,.025,1.45),fabric,0,RITUAL_TABLE_TOP+.014,.05,{castShadow:false});
 ritualBox(roomRoot,new THREE.BoxGeometry(3.74,.012,.025),gold,0,RITUAL_TABLE_TOP+.03,-.68,{castShadow:false});ritualBox(roomRoot,new THREE.BoxGeometry(3.74,.012,.025),gold,0,RITUAL_TABLE_TOP+.03,.78,{castShadow:false});
 for(const x of [-1.82,1.82])for(const z of [-.66,.76])ritualBox(roomRoot,new THREE.SphereGeometry(.028,16,12),gold,x,RITUAL_TABLE_TOP+.045,z,{castShadow:false,receiveShadow:false});
 // A shallow celadon spice dish replaces the deeper bowl; the ingredients remain individually draggable.
 const spiceDishGeo=new THREE.LatheGeometry([
  new THREE.Vector2(0,.020),new THREE.Vector2(.10,.020),new THREE.Vector2(.18,.024),
  new THREE.Vector2(.225,.038),new THREE.Vector2(.252,.068),new THREE.Vector2(.258,.086),
  new THREE.Vector2(.247,.094),new THREE.Vector2(.232,.078),new THREE.Vector2(.216,.058),
  new THREE.Vector2(.17,.050),new THREE.Vector2(.10,.049),new THREE.Vector2(0,.049)
 ],56);
 const spiceBowl=ritualBox(roomRoot,spiceDishGeo,celadon,-1.62,RITUAL_TABLE_TOP+.025,.02);spiceBowl.rotation.x=.015;ritualTag(spiceBowl,'spiceBowl');
 ritualSpiceLabelAnchor=new THREE.Object3D();ritualSpiceLabelAnchor.position.set(0,.67,0);spiceBowl.add(ritualSpiceLabelAnchor);
 const spiceFill=ritualBox(roomRoot,new THREE.CircleGeometry(.205,48),new THREE.MeshStandardMaterial({color:'#65503a',roughness:.98}),-1.62,RITUAL_TABLE_TOP+.078,.02,{castShadow:false});spiceFill.rotation.x=-Math.PI/2;
 const leafMats=['#796e43','#8b7848','#6c6742','#a18b54'].map(color=>new THREE.MeshStandardMaterial({color,roughness:.94,side:THREE.DoubleSide}));
 const leafGeo=new THREE.SphereGeometry(1,12,8);
 for(let i=0;i<13;i++){
  const angle=i*2.399,rr=.035+Math.sqrt(i/13)*.13;
  const leaf=ritualBox(roomRoot,leafGeo,leafMats[i%leafMats.length],-1.62+Math.cos(angle)*rr,RITUAL_TABLE_TOP+.101+(i%3)*.006,.02+Math.sin(angle)*rr,{scale:{x:.065+(i%3)*.008,y:.018,z:.034+(i%2)*.008},rotation:{x:(Math.random()-.5)*.4,y:angle,z:(Math.random()-.5)*.6},castShadow:true,receiveShadow:false});
  ritualTag(leaf,'spice');ritualSpiceMeshes.push(leaf);ritualSpiceHomes.push(leaf.position.clone());
 }
 // A shallow traditional charcoal brazier sits on the right. One glowing ember can be lifted
 // from the basin and placed into Suisui Duck to heat the aromatic material.
 const brazierBase=ritualBox(roomRoot,new THREE.CylinderGeometry(.205,.245,.075,48),bronze,1.66,RITUAL_TABLE_TOP+.035,.05,{castShadow:true,receiveShadow:true});
 const brazierProfile=[new THREE.Vector2(0,0),new THREE.Vector2(.16,.005),new THREE.Vector2(.235,.028),new THREE.Vector2(.295,.078),new THREE.Vector2(.335,.145),new THREE.Vector2(.345,.19),new THREE.Vector2(.333,.207),new THREE.Vector2(.313,.198),new THREE.Vector2(.292,.154),new THREE.Vector2(.255,.105),new THREE.Vector2(.205,.071),new THREE.Vector2(.12,.060),new THREE.Vector2(0,.060)];
 const brazier=ritualBox(roomRoot,new THREE.LatheGeometry(brazierProfile,64),iron,1.66,RITUAL_TABLE_TOP+.065,.05,{castShadow:true,receiveShadow:true});ritualTag(brazier,'charcoalBrazier');
 const brazierRim=ritualBox(roomRoot,new THREE.TorusGeometry(.337,.018,14,64),bronze,1.66,RITUAL_TABLE_TOP+.268,.05,{castShadow:true,receiveShadow:true});brazierRim.rotation.x=Math.PI/2;
 const brazierInnerRim=ritualBox(roomRoot,new THREE.TorusGeometry(.292,.009,10,56),gold,1.66,RITUAL_TABLE_TOP+.228,.05,{castShadow:false,receiveShadow:false});brazierInnerRim.rotation.x=Math.PI/2;
 const ashBed=ritualBox(roomRoot,new THREE.CircleGeometry(.285,48),new THREE.MeshStandardMaterial({color:'#55483c',roughness:1}),1.66,RITUAL_TABLE_TOP+.154,.05,{castShadow:false,receiveShadow:false});ashBed.rotation.x=-Math.PI/2;
 const ashDustMat=new THREE.MeshStandardMaterial({color:'#817568',roughness:1});
 for(let i=0;i<18;i++){const a=i*2.399,r=.045+Math.sqrt(i/18)*.225;ritualBox(roomRoot,new THREE.SphereGeometry(.012+(i%3)*.004,8,6),ashDustMat,1.66+Math.cos(a)*r,RITUAL_TABLE_TOP+.159,.05+Math.sin(a)*r,{scale:{x:1.4,y:.35,z:1},castShadow:false,receiveShadow:false});}
 const coalMat=new THREE.MeshStandardMaterial({color:'#282321',roughness:.98,metalness:.02,emissive:'#371007',emissiveIntensity:.24});
 const coalHotMat=new THREE.MeshStandardMaterial({color:'#8b2c12',roughness:.92,emissive:'#d63b0c',emissiveIntensity:1.15});
 const coalCoreMat=new THREE.MeshBasicMaterial({color:'#ff8a34'});
 const addRestingCoal=(x,z,scale=1,hot=false)=>{
  const lump=ritualBox(roomRoot,new THREE.DodecahedronGeometry(.105,0),coalMat,x,RITUAL_TABLE_TOP+.205,z,{scale:{x:1.28*scale,y:.64*scale,z:.92*scale},rotation:{x:.18,y:x*2.1,z:.24},castShadow:true,receiveShadow:false});
  if(hot){ritualBox(roomRoot,new THREE.IcosahedronGeometry(.041,1),coalHotMat,x-.012,RITUAL_TABLE_TOP+.247,z+.008,{scale:{x:1.15,y:.52,z:.88},castShadow:false,receiveShadow:false});ritualBox(roomRoot,new THREE.SphereGeometry(.014,10,8),coalCoreMat,x+.018,RITUAL_TABLE_TOP+.251,z-.012,{castShadow:false,receiveShadow:false});}
  return lump;
 };
 addRestingCoal(1.49,.045,.92,true);addRestingCoal(1.80,.075,.88,false);addRestingCoal(1.68,.235,.82,true);
 const charcoalGroup=new THREE.Group();charcoalGroup.name='GlowingCharcoalEmber';charcoalGroup.position.set(1.655,RITUAL_TABLE_TOP+.232,-.015);roomRoot.add(charcoalGroup);ritualTag(charcoalGroup,'charcoal');
 ritualCharcoalLabelAnchor=new THREE.Object3D();ritualCharcoalLabelAnchor.position.set(0,.275,0);charcoalGroup.add(ritualCharcoalLabelAnchor);
 const emberShell=ritualBox(charcoalGroup,new THREE.DodecahedronGeometry(.112,0),coalMat,0,0,0,{scale:{x:1.18,y:.70,z:.92},rotation:{x:.20,y:.65,z:-.18},castShadow:true,receiveShadow:false});
 ritualBox(charcoalGroup,new THREE.IcosahedronGeometry(.066,1),coalHotMat,-.008,.043,.004,{scale:{x:1.10,y:.55,z:.90},rotation:{x:.12,y:.42,z:.18},castShadow:false,receiveShadow:false});
 // Fine, branching ember fissures make the charcoal read as glowing heat rather than flame.
 const crackMat=new THREE.MeshBasicMaterial({color:'#ff9b45'});
 for(const pts of [[[-.062,.048,-.015],[-.025,.066,-.006],[.004,.059,.012],[.046,.048,.018]],[[-.018,.069,-.005],[-.031,.054,.024],[-.020,.043,.047]],[[.006,.059,.012],[.028,.070,.038]]]){const curve=new THREE.CatmullRomCurve3(pts.map(p=>new THREE.Vector3(...p)));const crack=ritualBox(charcoalGroup,new THREE.TubeGeometry(curve,12,.0045,5,false),crackMat,0,0,0,{castShadow:false,receiveShadow:false});}
 const emberPin=new THREE.Mesh(new THREE.SphereGeometry(.012,10,8),coalCoreMat);emberPin.position.set(.012,.083,-.018);charcoalGroup.add(emberPin);
 ritualIncenseStick=charcoalGroup;ritualIncenseStickHome=charcoalGroup.position.clone();
 const coalLight=new THREE.PointLight(0xf05a20,.50,1.45,2);coalLight.position.set(0,.075,0);charcoalGroup.add(coalLight);
 charcoalGroup.userData.coalLight=coalLight;charcoalGroup.userData.coalHotMaterial=coalHotMat;
 // Keep the tabletop free of printed instruction paper; the small incense spoon remains available.
 const spoon=ritualBox(roomRoot,new THREE.SphereGeometry(.075,20,12),gold,-.85,RITUAL_TABLE_TOP+.065,.56,{scale:{x:1.25,y:.22,z:.65}});ritualBox(roomRoot,new THREE.CylinderGeometry(.012,.018,.38,12),bronze,-.63,RITUAL_TABLE_TOP+.065,.53,{rotation:{x:Math.PI/2,y:0,z:-.3}});
 // Level 2 tabletop vessel: restore the original two-piece Suisui Duck incense bowl and removable lid.
 // Keep the original tabletop position, scale and existing open-lid interaction.
 ritualDuck=new THREE.Group();ritualDuck.name='Level2_ImportedIncenseBowl';
 ritualDuckScale=.84;
 ritualDuck.position.set(.03,RITUAL_TABLE_TOP+.008,.04);
 ritualDuck.scale.setScalar(.74);
 roomRoot.add(ritualDuck);ritualTag(ritualDuck,'duckBody');
 ritualOpeningY=.81; // Updated to the imported model's actual top edge after GLB parsing.
 loadBundledRitualBowlModel(ritualDuck);
 const innerMat=new THREE.MeshStandardMaterial({color:'#443a2d',roughness:.92,side:THREE.DoubleSide});
 const cavity=ritualBox(ritualDuck,new THREE.CircleGeometry(.59,64),innerMat,0,ritualOpeningY-.012+RITUAL_LID_SEAT_OFFSET,0,{castShadow:false,receiveShadow:false});cavity.rotation.x=-Math.PI/2;ritualTag(cavity,'cavity');ritualCavityDisk=cavity;cavity.visible=false; // Hide the dark grey spacer layer between the lid and bowl.
 ritualHerbBed=new THREE.Group();ritualHerbBed.name='IncenseBed';ritualHerbBed.position.set(0,ritualOpeningY+.035,0);ritualDuck.add(ritualHerbBed);
 const bedColors=['#74663d','#9a7a40','#79684b','#ba8b4d'];
 for(let i=0;i<9;i++){const a=i*2.4,r=.025+Math.sqrt(i/9)*.09;const leaf=ritualBox(ritualHerbBed,new THREE.SphereGeometry(1,12,8),new THREE.MeshStandardMaterial({color:bedColors[i%bedColors.length],roughness:.96}),Math.cos(a)*r,(i%3)*.006,Math.sin(a)*r,{scale:{x:.038,y:.012,z:.022},rotation:{y:a,z:(i%2?-.45:.4)},castShadow:false,receiveShadow:false});}
 ritualHerbBed.visible=false;
 ritualLidGroup=new THREE.Group();ritualLidGroup.name='RemovableIncenseLid';ritualLidGroup.position.set(RITUAL_LID_X_OFFSET,ritualLidBaseY(),0);ritualDuck.add(ritualLidGroup);ritualTag(ritualLidGroup,'lid');
 // Restore the matching original uploaded duck-incense lid GLB for the open/close interaction.
 loadBundledRitualLidModel(ritualLidGroup);
 ritualBeakLocal=new THREE.Vector3(0,ritualOpeningY+.12,0);
 // A dim bed of glowing embers appears inside the burner after the charcoal is placed.
 ritualFlameGroup=new THREE.Group();ritualFlameGroup.name='AromaticEmberGlow';roomRoot.add(ritualFlameGroup);
 const chamberCoalMat=new THREE.MeshStandardMaterial({color:'#622416',emissive:'#e33c12',emissiveIntensity:1.05,roughness:.96});
 const chamberCoalCore=new THREE.MeshBasicMaterial({color:'#ff8a3c',transparent:true,opacity:.78});
 for(let i=0;i<4;i++){const a=i*1.57,r=.035+(i%2)*.025;ritualBox(ritualFlameGroup,new THREE.IcosahedronGeometry(.045,1),chamberCoalMat,Math.cos(a)*r,.025+(i%2)*.012,Math.sin(a)*r,{scale:{x:1.15,y:.52,z:.92},castShadow:false,receiveShadow:false});}
 ritualBox(ritualFlameGroup,new THREE.SphereGeometry(.025,12,8),chamberCoalCore,0,.053,0,{castShadow:false,receiveShadow:false});
 ritualFlameGroup.visible=false;
 ritualGlow=new THREE.PointLight(0xff642a,0,2.4,2);roomRoot.add(ritualGlow);
 // Soft warm practical light, cool window fill and a tighter key light cast shadows on the table.
 roomRoot.add(new THREE.HemisphereLight(0xeaf0ed,0x493a2c,1.00));
 // Broad warm daylight is the key; cool window light gently lifts the shadows.
 const key=new THREE.DirectionalLight(0xffe8d3,1.17);key.position.set(-4.2,7.5,5.6);key.castShadow=true;key.shadow.mapSize.width=2048;key.shadow.mapSize.height=2048;key.shadow.camera.left=-6.5;key.shadow.camera.right=6.5;key.shadow.camera.top=6.5;key.shadow.camera.bottom=-5.8;key.shadow.camera.near=.3;key.shadow.camera.far=19;key.shadow.bias=-.00010;key.shadow.normalBias=.014;key.shadow.radius=4;roomRoot.add(key);
 const windowFill=new THREE.DirectionalLight(0xdce8e9,.68);windowFill.position.set(-.5,4.8,-4.0);roomRoot.add(windowFill);
 const frontSoftFill=new THREE.DirectionalLight(0xffd9b0,.20);frontSoftFill.position.set(4.5,3.4,5.2);roomRoot.add(frontSoftFill);
 const bounce=new THREE.DirectionalLight(0xb98e6d,.24);bounce.position.set(-3,2.6,3.6);roomRoot.add(bounce);
 const roomAmbience=new THREE.PointLight(0xd9ad72,.12,9,2);roomAmbience.position.set(0,3.2,-1.8);roomRoot.add(roomAmbience);
 // Clear in-world step marker: a muted-gold ring and downward pointer that follows the active task.
 ritualGuideMarker=new THREE.Group();ritualGuideMarker.name='RitualCurrentActionMarker';
 const markerMat=new THREE.MeshBasicMaterial({color:'#d5ac6e',transparent:true,opacity:.92,depthWrite:false});
 ritualGuideMarkerRing=ritualBox(ritualGuideMarker,new THREE.TorusGeometry(.205,.014,10,44),markerMat,0,0,0,{castShadow:false,receiveShadow:false});ritualGuideMarkerRing.rotation.x=Math.PI/2;
 const markerArrowMat=new THREE.MeshBasicMaterial({color:'#e1bd7b',transparent:true,opacity:.96,depthWrite:false});
 ritualGuideMarkerArrow=ritualBox(ritualGuideMarker,new THREE.ConeGeometry(.055,.15,14),markerArrowMat,0,.22,0,{castShadow:false,receiveShadow:false});ritualGuideMarkerArrow.rotation.x=Math.PI;
 roomRoot.add(ritualGuideMarker);ritualGuideMarker.visible=false;
 roomRoot.visible=true;ritualResetState(false);
}
function captureTutorialCover(level){
 // Capture the actual WebGL scene shown by the game, not a drawn placeholder.
 // Level 1 is captured immediately before enterLevel2 hides the excavation scene;
 // Level 2 is captured immediately before the bedroom cutscene is dismissed.
 if(!renderer||!scene||!camera||!THREE||!renderer.domElement)return null;
 if(level!==1&&level!==2)return null;
 if(level===2&&(!roomRoot||!roomRoot.visible))return null;
 const width=960,height=540;
 try{
  const source=renderer.domElement;
  const previousTarget=renderer.getRenderTarget();
  // Force a fresh draw of the currently active, real 3D scene into the game's own
  // WebGL canvas, then copy those pixels synchronously before the browser presents
  // and clears the non-preserved drawing buffer.
  if(previousTarget!==null)renderer.setRenderTarget(null);
  if(!source.width||!source.height)throw new Error('The game canvas has no drawable pixels');
  const coverCamera=camera.clone();coverCamera.aspect=source.width/source.height;
  if(level===1){coverCamera.position.set(0,9.7,10.8);coverCamera.lookAt(0,-.38,0);}
  else{coverCamera.position.set(0,3.55,6.0);coverCamera.lookAt(0,1.90,.05);}
  coverCamera.updateProjectionMatrix();coverCamera.updateMatrixWorld(true);
  renderer.render(scene,coverCamera);
  const output=document.createElement('canvas');output.width=width;output.height=height;
  const ctx=output.getContext('2d',{alpha:false});
  if(!ctx)throw new Error('Could not create the cover image canvas');
  // Center-crop to 16:9 without stretching the actual scene screenshot.
  const sourceAspect=source.width/source.height,targetAspect=width/height;
  let sx=0,sy=0,sw=source.width,sh=source.height;
  if(sourceAspect>targetAspect){sw=source.height*targetAspect;sx=(source.width-sw)/2;}
  else if(sourceAspect<targetAspect){sh=source.width/targetAspect;sy=(source.height-sh)/2;}
  ctx.drawImage(source,sx,sy,sw,sh,0,0,width,height);
  const data=output.toDataURL('image/jpeg',.90);
  if(!data||!data.startsWith('data:image/jpeg'))throw new Error('The scene screenshot could not be encoded');
  saveLevelCoverSnapshot(level,data);
  if(previousTarget!==null)renderer.setRenderTarget(previousTarget);
  return data;
 }catch(error){
  console.error('Real 3D scene screenshot failed for Level '+level+':',error);
  try{if(renderer)renderer.setRenderTarget(null);}catch(_){ }
  if(!levelCoverSnapshots[level])levelCoverSnapshots[level]=null;
  return null;
 }
}
function captureLevel2OpenLidCover(){
 if(!THREE||!scene||!camera||!renderer)return null;
 const oldBackground=scene.background,oldFog=scene.fog;
 const oldPosition=camera.position.clone(),oldQuaternion=camera.quaternion.clone(),oldFov=camera.fov;
 const oldRoomVisible=roomRoot?roomRoot.visible:false;
 let oldLidPosition=null,oldLidRotation=null,oldLidVisible=true;
 const visibility=[];
 try{
  if(!roomRoot)makeRitualRoom();
  if(ritualLidGroup){oldLidPosition=ritualLidGroup.position.clone();oldLidRotation=ritualLidGroup.rotation.clone();oldLidVisible=ritualLidGroup.visible;}
  scene.children.forEach(object=>{
   if(object===roomRoot)return;
   let containsLight=!!object.isLight;
   if(!containsLight&&object.traverse)object.traverse(child=>{if(child.isLight)containsLight=true;});
   if(!containsLight){visibility.push([object,object.visible]);object.visible=false;}
  });
  roomRoot.visible=true;
  scene.background=new THREE.Color('#454035');
  scene.fog=new THREE.Fog('#454035',30,76);
  camera.position.set(0,3.55,6.0);camera.lookAt(0,1.90,.05);camera.updateProjectionMatrix();
  // Match the in-game open animation's final transform, but do not alter the
  // player's real progress or lid state after the thumbnail is captured.
  if(ritualLidGroup){
   ritualLidGroup.visible=true;
   ritualLidGroup.position.set(.35+RITUAL_LID_X_OFFSET,ritualLidBaseY()+.29,.11);
   ritualLidGroup.rotation.set(.12,0,-.62);
  }
  return captureTutorialCover(2);
 }catch(error){
  console.warn('The open-lid Level 2 scene cover could not be captured yet:',error);
  return null;
 }finally{
  visibility.forEach(([object,visible])=>{if(object&&object.parent===scene)object.visible=visible;});
  if(roomRoot)roomRoot.visible=oldRoomVisible;
  if(ritualLidGroup&&oldLidPosition&&oldLidRotation){ritualLidGroup.position.copy(oldLidPosition);ritualLidGroup.rotation.copy(oldLidRotation);ritualLidGroup.visible=oldLidVisible;}
  scene.background=oldBackground;scene.fog=oldFog;
  camera.position.copy(oldPosition);camera.quaternion.copy(oldQuaternion);camera.fov=oldFov;camera.updateProjectionMatrix();
 }
}
function captureLevel2CoverForLaunch(){
 if(!THREE||!scene||!camera||!renderer)return null;
 const oldBackground=scene.background,oldFog=scene.fog;
 const oldPosition=camera.position.clone(),oldQuaternion=camera.quaternion.clone(),oldFov=camera.fov;
 const oldRoomVisible=roomRoot?roomRoot.visible:false;
 const visibility=[];
 try{
  if(!roomRoot)makeRitualRoom();
  // Hide the excavation geometry but retain scene lights, so this is a clean capture
  // of the actual Level 2 incense room rather than a composite of both levels.
  scene.children.forEach(object=>{
   if(object===roomRoot)return;
   let containsLight=!!object.isLight;
   if(!containsLight&&object.traverse)object.traverse(child=>{if(child.isLight)containsLight=true;});
   if(!containsLight){visibility.push([object,object.visible]);object.visible=false;}
  });
  roomRoot.visible=true;
  scene.background=new THREE.Color('#454035');
  scene.fog=new THREE.Fog('#454035',30,76);
  camera.position.set(0,3.55,6.0);camera.lookAt(0,1.90,.05);camera.updateProjectionMatrix();
  ritualResetState(false);
  return captureTutorialCover(2);
 }catch(error){
  console.warn('The initial Level 2 scene cover could not be captured yet:',error);
  return null;
 }finally{
  visibility.forEach(([object,visible])=>{if(object&&object.parent===scene)object.visible=visible;});
  if(roomRoot)roomRoot.visible=oldRoomVisible;
  scene.background=oldBackground;scene.fog=oldFog;
  camera.position.copy(oldPosition);camera.quaternion.copy(oldQuaternion);camera.fov=oldFov;camera.updateProjectionMatrix();
 }
}
function captureInitialLevelCovers(){
 loadCachedLevelCovers();
 // Level 03 is captured on first entry from the native Three.js scene.
 try{captureTutorialCover(1);}catch(error){console.warn('Level 1 cover capture deferred:',error);}
 if(!window.suisuiMobile)try{captureLevel2OpenLidCover();}catch(error){console.warn('Level 2 open-lid cover capture deferred:',error);}
 updateLevelCoverImages();
}
function updateLevelCoverImages(){
 [1,2,3].forEach(level=>{
  const image=$('levelCoverImage'+level);if(!image)return;
  const fallback=image.parentElement?.querySelector('.levelCoverFallback');
  // Level 3 cover is generated from the locally assembled Three.js scene below.
  const data=levelCoverSnapshots[level];
  image.classList.remove('ready');
  if(!data){image.removeAttribute('src');if(fallback)fallback.style.display='grid';return;}
  image.onload=()=>{image.classList.add('ready');if(fallback)fallback.style.display='none';};
  image.onerror=()=>{image.classList.remove('ready');if(fallback)fallback.style.display='grid';console.error('Level '+level+' real-scene cover image failed to load.');};
  image.src=data;
  // Cached data URLs can be complete before the onload callback is observed.
  if(image.complete&&image.naturalWidth>0){image.classList.add('ready');if(fallback)fallback.style.display='none';}
 });
}
// Load previously captured scene thumbnails before the 3D engine finishes booting.
// Fresh screenshots replace these cached images once all three scenes are prepared.
loadCachedLevelCovers();
updateLevelCoverImages();
let levelGuideDuckRenderer=null,levelGuideDuckScene=null,levelGuideDuckCamera=null,levelGuideDuckModel=null,levelGuideDuckSource=null,levelGuideDuckRAF=0,levelGuideDuckActive=false,levelGuideDuckStart=0;
let levelGuideDuckMotion=null,levelGuideDuckLastRender=0,levelGuideDuckClickBound=false,levelGuideDuckBubbleTimer=0,levelGuidePendingUnlock=null;
function setupLevelGuideRoamer(){
 const overlay=$('levelSelectOverlay'),host=$('levelGuideMascot');if(!overlay||!host)return false;
 const panel=overlay.querySelector('.levelGuidePanel');
 if(panel){panel.style.display='none';panel.setAttribute('aria-hidden','true');}
 host.classList.add('levelGuideRoamer');host.setAttribute('aria-label','Suisui Duck roaming guide');
 if(host.parentElement!==overlay)overlay.appendChild(host);
 let bubble=$('levelGuideBubble');
 if(!bubble){bubble=document.createElement('div');bubble.id='levelGuideBubble';bubble.className='levelGuideBubble';bubble.setAttribute('role','status');bubble.setAttribute('aria-live','polite');overlay.appendChild(bubble);}
 if(!levelGuideDuckClickBound){
  overlay.addEventListener('click',event=>{
   const target=event.target;
   if(target&&target.closest&&target.closest('.levelCard,.levelSelectHeader,button,a,input,select,textarea,[role="button"],#levelGuideMascot,#levelGuideBubble'))return;
   if(!levelGuideDuckActive)return;
   const rect=overlay.getBoundingClientRect(),bounds=levelGuideDuckBounds();
   const x=event.clientX-rect.left+overlay.scrollLeft;
   const y=event.clientY-rect.top+overlay.scrollTop;
   hideLevelGuideBubble();setLevelGuideDuckDestination(x,y,'click');
  });
  levelGuideDuckClickBound=true;
 }
 return true;
}
function levelGuideDuckBounds(){
 const overlay=$('levelSelectOverlay');
 const width=overlay?Math.max(1,overlay.clientWidth):window.innerWidth;
 const height=overlay?Math.max(overlay.clientHeight,overlay.scrollHeight):window.innerHeight;
 return {width,height};
}
function resizeLevelGuideDuck(){
 if(!levelGuideDuckRenderer||!levelGuideDuckCamera)return;
 const host=$('levelGuideMascot');if(!host)return;
 const width=Math.max(1,host.clientWidth||124),height=Math.max(1,host.clientHeight||142);
 levelGuideDuckRenderer.setSize(width,height,false);levelGuideDuckCamera.aspect=width/height;levelGuideDuckCamera.updateProjectionMatrix();
}
function clampGuideDuckPoint(x,y){
 const b=levelGuideDuckBounds(),host=$('levelGuideMascot');
 const halfW=(host?.clientWidth||124)*.5,halfH=(host?.clientHeight||142)*.5;
 return {x:Math.max(halfW+8,Math.min(b.width-halfW-8,x)),y:Math.max(halfH+8,Math.min(b.height-halfH-12,y))};
}
function hideLevelGuideBubble(){
 const bubble=$('levelGuideBubble');if(bubble)bubble.classList.remove('show');
 if(levelGuideDuckBubbleTimer){clearTimeout(levelGuideDuckBubbleTimer);levelGuideDuckBubbleTimer=0;}
}
function showLevelGuideBubble(message){
 const bubble=$('levelGuideBubble'),motion=levelGuideDuckMotion;if(!bubble||!motion)return;
 bubble.textContent=message;
 const b=levelGuideDuckBounds(),host=$('levelGuideMascot'),w=host?.clientWidth||124;
 const bubbleW=Math.min(250,b.width-28);
 let left=motion.x+w*.45;
 if(left+bubbleW>b.width-12)left=motion.x-w*.55-bubbleW;
 left=Math.max(12,Math.min(b.width-bubbleW-12,left));
 let top=motion.y-72;if(top<56)top=motion.y+48;
 top=Math.max(12,Math.min(b.height-90,top));
 bubble.style.left=left+'px';bubble.style.top=top+'px';bubble.classList.add('show');
 if(levelGuideDuckBubbleTimer)clearTimeout(levelGuideDuckBubbleTimer);
 levelGuideDuckBubbleTimer=setTimeout(()=>{bubble.classList.remove('show');levelGuideDuckBubbleTimer=0;},5200);
}
function setLevelGuideDuckDestination(x,y,mode='click',speech=''){
 if(!levelGuideDuckMotion)return;
 const p=clampGuideDuckPoint(x,y),m=levelGuideDuckMotion;
 m.targetX=p.x;m.targetY=p.y;m.mode=mode==='unlock'?'hop':'move';m.kind=mode;m.speech=speech||'';m.speed=mode==='unlock'?210:190;
 if(mode==='unlock'){
  m.hopStart=performance.now();m.hopDuration=1450;m.fromX=m.x;m.fromY=m.y;
 }
}
function chooseLevelGuideWanderTarget(){
 const m=levelGuideDuckMotion;if(!m)return;
 const b=levelGuideDuckBounds(),host=$('levelGuideMascot');
 const margin=Math.min(78,b.width*.16),halfH=(host?.clientHeight||142)*.5;
 const minY=Math.max(halfH+74,Math.min(190,b.height*.24));
 const maxY=Math.max(minY+36,b.height-halfH-18);
 const x=margin+Math.random()*Math.max(20,b.width-margin*2);
 const y=minY+Math.random()*Math.max(20,maxY-minY);
 const p=clampGuideDuckPoint(x,y);m.targetX=p.x;m.targetY=p.y;m.mode='move';m.kind='wander';m.speed=72+Math.random()*44;
}
function guideDuckSpeakForUnlock(level){
 if(level===2)return 'Yay! Level 2 is unlocked. Let’s explore the incense ritual!';
 if(level===3)return 'A royal ceremony awaits! Come and discover the palace!';
 return 'A new adventure is waiting. Let’s go!';
}
function resizeLevelGuideDuck(){
 if(!levelGuideDuckRenderer||!levelGuideDuckCamera)return;
 const host=$('levelGuideMascot');if(!host)return;
 // Match the mascot's visible vertical frame to the complete guide copy:
 // top of the name line through the bottom of the supporting line.
 const speech=host.nextElementSibling;
 if(speech){
  const speechHeight=Math.ceil(speech.getBoundingClientRect().height);
  if(speechHeight>0)host.style.setProperty('height',speechHeight+'px','important');
 }
 const width=Math.max(1,host.clientWidth),height=Math.max(1,host.clientHeight);
 levelGuideDuckRenderer.setSize(width,height,false);levelGuideDuckCamera.aspect=width/height;levelGuideDuckCamera.updateProjectionMatrix();
}
function ensureLevelGuideDuck(){
 if(!setupLevelGuideRoamer())return false;
 const host=$('levelGuideMascot'),image=$('levelGuideDuckImage');
 if(!host||!image)return false;
 image.draggable=false;
 image.alt='Suisui Duck guide mascot';
 return true;
}
function animateLevelGuideDuck(now){
 const overlay=$('levelSelectOverlay');
 if(!levelGuideDuckActive||!overlay?.classList.contains('show')){levelGuideDuckRAF=0;return;}
 const m=levelGuideDuckMotion,host=$('levelGuideMascot');
 const dt=Math.min(.05,Math.max(.001,(now-(m?.lastTime||now-16))*.001));if(m)m.lastTime=now;
 let moving=false,drawY=m?.y||100,face=1;
 if(m){
  if(m.mode==='hop'){
   const p=Math.min(1,(now-m.hopStart)/m.hopDuration),e=p*p*(3-2*p);
   m.x=m.fromX+(m.targetX-m.fromX)*e;m.y=m.fromY+(m.targetY-m.fromY)*e;
   drawY=Math.max((host?.clientHeight||142)*.5+8,m.y-Math.abs(Math.sin(Math.PI*p*3))*43*(1-p*.25));moving=true;face=m.targetX>=m.fromX?1:-1;
   if(p>=1){m.x=m.targetX;m.y=m.targetY;m.mode='pause';m.pauseUntil=now+5200;showLevelGuideBubble(m.speech||'Let’s begin!');m.speech='';}
  }else if(m.mode==='move'){
   const dx=m.targetX-m.x,dy=m.targetY-m.y,d=Math.hypot(dx,dy);face=dx>=0?1:-1;
   if(d>2){const step=Math.min(d,m.speed*dt);m.x+=dx/d*step;m.y+=dy/d*step;moving=true;}
   else{
    m.x=m.targetX;m.y=m.targetY;
    if(m.route&&m.route.length){const next=m.route.shift();m.targetX=next.x;m.targetY=next.y;m.mode='move';moving=true;}
    else if(m.unlockHopPending){m.mode='hop';m.hopStart=now;m.hopDuration=920;m.fromX=m.x;m.fromY=m.y;m.targetX=m.x;m.targetY=m.y;m.unlockHopPending=false;moving=true;}
    else{m.mode='pause';m.pauseUntil=now+(m.kind==='click'?260:480+Math.random()*450);}
   }
  }else if(m.mode==='pause'&&now>=m.pauseUntil){chooseLevelGuideWanderTarget();}
  drawY=m.mode==='hop'?drawY:m.y;
  const bb=levelGuideDuckBounds(),hw=(host?.clientWidth||124)*.5,hh=(host?.clientHeight||142)*.5;m.x=Math.max(hw+8,Math.min(bb.width-hw-8,m.x));m.y=Math.max(hh+8,Math.min(bb.height-hh-12,m.y));
  if(host){const w=host.clientWidth||124,h=host.clientHeight||142;host.style.left=(m.x-w*.5)+'px';host.style.top=(drawY-h*.5)+'px';host.style.opacity='1';host.style.transform=face>0?'scaleX(1)':'scaleX(-1)';}
  if(levelGuideDuckModel){
   const targetRot=face>0?-.68:.68;
   levelGuideDuckModel.rotation.y+=(targetRot-levelGuideDuckModel.rotation.y)*Math.min(1,dt*7);
   // Gentle whole-body locomotion only: no added limb bones or articulated run cycle.
   // Keep the duck grounded with a small, soft step bounce and subtle body lean.
   levelGuideDuckModel.rotation.z=(moving?-.012*face:0)+Math.sin(now*.0022)*.005;
   levelGuideDuckModel.position.y=moving?Math.abs(Math.sin(now*.018))*.022:Math.sin(now*.0018)*.004;
  }
 }
 if(levelGuideDuckRenderer&&levelGuideDuckScene&&levelGuideDuckCamera&&now-levelGuideDuckLastRender>30){levelGuideDuckRenderer.render(levelGuideDuckScene,levelGuideDuckCamera);levelGuideDuckLastRender=now;}
 levelGuideDuckRAF=requestAnimationFrame(animateLevelGuideDuck);
}
function startLevelGuideDuck(){
 if(!ensureLevelGuideDuck())return;
 levelGuideDuckActive=true;levelGuideDuckStart=performance.now();
 const overlay=$('levelSelectOverlay'),host=$('levelGuideMascot'),b=levelGuideDuckBounds();
 if(!levelGuideDuckMotion){
  const p=clampGuideDuckPoint(Math.max(84,b.width*.17),Math.max(180,b.height*.58));
  levelGuideDuckMotion={x:p.x,y:p.y,targetX:p.x,targetY:p.y,mode:'pause',pauseUntil:performance.now()+350,lastTime:performance.now(),speed:90,kind:'wander'};
 }else{
  const p=clampGuideDuckPoint(levelGuideDuckMotion.x,levelGuideDuckMotion.y);levelGuideDuckMotion.x=p.x;levelGuideDuckMotion.y=p.y;
 }
 if(host)host.style.opacity='1';
 if(!levelGuideDuckRAF)levelGuideDuckRAF=requestAnimationFrame(animateLevelGuideDuck);
}
function stopLevelGuideDuck(){
 levelGuideDuckActive=false;if(levelGuideDuckRAF)cancelAnimationFrame(levelGuideDuckRAF);levelGuideDuckRAF=0;
 hideLevelGuideBubble();const host=$('levelGuideMascot');if(host){host.style.opacity='0';host.style.removeProperty('transform');}
}
function celebrateLevelUnlock(level){
 const card=document.querySelector(`[data-level-select="${level}"]`),overlay=$('levelSelectOverlay');if(!card||!overlay)return;
 const rect=card.getBoundingClientRect();
 if(rect.left<8||rect.right>window.innerWidth-8||rect.top<18||rect.bottom>window.innerHeight-18)card.scrollIntoView({behavior:'smooth',block:'nearest',inline:'center'});
 window.setTimeout(()=>{
  if(!levelGuideDuckActive||!overlay.classList.contains('show'))return;
  const overlayRect=overlay.getBoundingClientRect(),cardRect=card.getBoundingClientRect();
  const host=$('levelGuideMascot'),h=host?.clientHeight||142;
  const x=cardRect.left-overlayRect.left+overlay.scrollLeft+cardRect.width*.5;
  const y=cardRect.top-overlayRect.top+overlay.scrollTop-h*.5-9;
  setLevelGuideDuckDestination(x,y,'unlock',guideDuckSpeakForUnlock(level));
 },420);
}
const ADVENTURE_PROGRESS_KEY='suisuiAdventureProgress_v1';
// Museum collection is independent of replayable level progress. Do not use an
// /unlock|progress|completion/ key name: the startup reset intentionally clears
// those legacy adventure-progress keys.
const SUISUI_MUSEUM_YONGLE_KEY='suisuiMuseumYongle_v1';
let suisuiMuseumYongleEarned=false;
function isSuisuiMuseumYongleAvailable(){
 if(suisuiMuseumYongleEarned)return true;
 if(typeof adventureProgress!=='undefined'&&adventureProgress.completedLevels.includes(3))return true;
 try{return localStorage.getItem(SUISUI_MUSEUM_YONGLE_KEY)==='1';}
 catch(error){return false;}
}
function awardSuisuiMuseumYongle(){
 suisuiMuseumYongleEarned=true;
 try{localStorage.setItem(SUISUI_MUSEUM_YONGLE_KEY,'1');}
 catch(error){console.warn('Museum collection save is unavailable in this browser.',error);}
 window.dispatchEvent(new CustomEvent('suisui-museum-collection-changed',{detail:{artifact:'yongleCenser',available:true}}));
}
// The museum award survives replays while each new page launch resets level progression.
// This key intentionally excludes "unlock/progress/completion/collected" because those
// names are removed by the adventure's legacy-progress cleanup at startup.
const SUISUI_MUSEUM_DUCK_KEY='suisuiMuseumDuckAward_v1';
let suisuiMuseumDuckEarned=false;
function isSuisuiMuseumDuckAvailable(){
 if(suisuiMuseumDuckEarned)return true;
 if(typeof adventureProgress!=='undefined'&&adventureProgress.completedLevels.includes(1))return true;
 try{return localStorage.getItem(SUISUI_MUSEUM_DUCK_KEY)==='1';}
 catch(error){return false;}
}
function awardSuisuiMuseumDuck(){
 if(suisuiMuseumDuckEarned)return;
 suisuiMuseumDuckEarned=true;
 try{localStorage.setItem(SUISUI_MUSEUM_DUCK_KEY,'1');}
 catch(error){console.warn('Suisui Duck museum award could not be saved.',error);}
 window.dispatchEvent(new CustomEvent('suisui-museum-collection-changed',{detail:{artifact:'duck',available:true}}));
}

let adventureProgress={maxUnlockedLevel:1,completedLevels:[]};
window.__suisuiSelectedLevelForPet=window.__suisuiSelectedLevelForPet||1;
function loadAdventureProgress(){
 // Every fresh page launch starts a new adventure. Unlock/completion state is
 // session-only and is never restored from browser storage.
 adventureProgress={maxUnlockedLevel:1,completedLevels:[]};
 try{
  localStorage.removeItem(ADVENTURE_PROGRESS_KEY);
  // Clear legacy save/progress keys from earlier builds, but preserve level-cover
  // thumbnails: those are presentation assets, not gameplay progress.
  const staleKeys=[];
  for(let i=0;i<localStorage.length;i++){
   const key=localStorage.key(i);
   if(key&&/^suisui/i.test(key)&&/(progress|save|completion|unlock|collected|ritualstate)/i.test(key)&&!/^suisuiLevelCover_/i.test(key))staleKeys.push(key);
  }
  staleKeys.forEach(key=>localStorage.removeItem(key));
 }catch(error){
  console.warn('Previous adventure progress could not be cleared.',error);
 }
}
function saveAdventureProgress(){
 // Keep unlocks and completions for the current play session only.
 // A page reload or a new visit starts again from Level 01.
}
function updateLevelGuideDialogue(){
 const words=$('levelGuideWords'),sub=$('levelGuideSub');
 const done1=adventureProgress.completedLevels.includes(1),done2=adventureProgress.completedLevels.includes(2),done3=adventureProgress.completedLevels.includes(3);
 if(done3){
  if(words)words.textContent='Magnificent! Ceremony complete.';
  if(sub)sub.textContent='All three levels are complete. You can replay any unlocked adventure.';
 }else if(done2){
  if(words)words.textContent='Ready for the royal ceremony!';
  if(sub)sub.textContent='Level 03 is now unlocked. Choose it to begin the royal ceremony.';
 }else if(done1){
  if(words)words.textContent='Let’s explore Suisui Duck.';
  if(sub)sub.textContent='Level 02 is now unlocked. Choose it to begin the incense ritual.';
 }else{
  if(words)words.textContent='Find Suisui Duck at the excavation site.';
  if(sub)sub.textContent='Complete Level 01 to unlock Level 02.';
 }
}
function updateLevelSelectCards(){
 document.querySelectorAll('[data-level-select]').forEach(card=>{
  const level=Number(card.dataset.levelSelect),unlocked=level>=1&&level<=adventureProgress.maxUnlockedLevel,completed=adventureProgress.completedLevels.includes(level);
  card.classList.toggle('available',unlocked);card.classList.toggle('locked',!unlocked);
  card.setAttribute('aria-disabled',String(!unlocked));card.tabIndex=unlocked?0:-1;
  const kicker=card.querySelector('.levelCardKicker'),status=card.querySelector('.levelStatus'),action=card.querySelector('.levelCardAction');
  if(kicker)kicker.textContent=!unlocked?`LOCKED · COMPLETE LEVEL 0${level-1}`:(completed?(level===3?'ROYAL CEREMONY · COMPLETED':'COMPLETED'):(level===1?'FIRST ADVENTURE':level===3?'ROYAL RITUAL · UNLOCKED':'TUTORIAL · UNLOCKED'));
  if(status)status.textContent=!unlocked?'Locked':completed?'Completed':'Available';
  if(action)action.textContent=!unlocked?'Locked 🔒':completed?'Replay ↗':level===1?'Start Adventure ↗':level===3?'Begin Ceremony ↗':'Start Level ↗';
 });
 updateLevelGuideDialogue();
 const title=$('levelSelectTitle'),subtitle=$('levelSelectSubtitle');
 if(title)title.textContent="Suisui Duck's Adventure";
 if(subtitle)subtitle.textContent=`Level 0${adventureProgress.maxUnlockedLevel} available · Complete it to unlock the next level.`;
}
function completeAdventureLevel(level){
 const oldMax=adventureProgress.maxUnlockedLevel;
 if(!adventureProgress.completedLevels.includes(level))adventureProgress.completedLevels.push(level);
 if(level===3)awardSuisuiMuseumYongle();
 if(level<3)adventureProgress.maxUnlockedLevel=Math.min(3,Math.max(adventureProgress.maxUnlockedLevel,level+1));
 if(adventureProgress.maxUnlockedLevel>oldMax){
  // The frame-sequence pet is the sole owner of level-unlock celebrations.
  // Do not queue the legacy 3D guide celebration (it can replay elsewhere).
  levelGuidePendingUnlock=null;
  window.dispatchEvent(new CustomEvent('suisui-level-unlocked',{detail:{level:adventureProgress.maxUnlockedLevel}}));
 }
 saveAdventureProgress();updateLevelSelectCards();
}
let level1GuideDuckRAF=0,level1GuideDuckActive=false,level1GuideDuckLastRender=0;
function stopLevel1DuckGuide(){
 hideLevel1InputUI();
 level1GuideDuckActive=false;
 if(level1GuideDuckRAF)cancelAnimationFrame(level1GuideDuckRAF);
 level1GuideDuckRAF=0;
 const panel=$('level1DuckGuidePanel');
 if(panel){panel.classList.remove('show');panel.setAttribute('aria-hidden','true');}
}
function animateLevel1DuckGuide(now){
 const panel=$('level1DuckGuidePanel');
 if(!level1GuideDuckActive||currentLevel!==1||!panel?.classList.contains('show')){level1GuideDuckRAF=0;return;}
 if(levelGuideDuckModel){
  levelGuideDuckModel.rotation.y=.12+Math.sin(now*.00115)*.20;
  levelGuideDuckModel.rotation.z=Math.sin(now*.0028)*.012;
  levelGuideDuckModel.position.y=.008+Math.sin(now*.0025)*.008;
 }
 if(levelGuideDuckRenderer&&levelGuideDuckScene&&levelGuideDuckCamera&&now-level1GuideDuckLastRender>32){
  levelGuideDuckRenderer.render(levelGuideDuckScene,levelGuideDuckCamera);level1GuideDuckLastRender=now;
 }
 level1GuideDuckRAF=requestAnimationFrame(animateLevel1DuckGuide);
}
function startLevel1DuckGuide(){
 const panel=$('level1DuckGuidePanel'),slot=$('level1DuckGuideAvatarSlot'),host=$('levelGuideMascot');
 if(!panel||!slot||!host)return;
 // The mascot renderer is normally prepared by the adventure-map screen. If
 // startup was unusually fast, prepare it before reparenting its canvas.
 if(!levelGuideDuckRenderer)ensureLevelGuideDuck();
 stopLevelGuideDuck();
 host.classList.remove('levelGuideRoamer');
 host.style.removeProperty('position');host.style.removeProperty('left');host.style.removeProperty('top');
 host.style.removeProperty('right');host.style.removeProperty('bottom');host.style.removeProperty('width');host.style.removeProperty('height');
 host.style.opacity='1';
 if(host.parentElement!==slot)slot.appendChild(host);
 panel.classList.add('show');panel.setAttribute('aria-hidden','false');
 level1GuideDuckActive=true;
 requestAnimationFrame(()=>{
  resizeLevelGuideDuck();
  if(levelGuideDuckModel){levelGuideDuckModel.rotation.set(0,0,0);levelGuideDuckModel.position.y=0;}
  if(levelGuideDuckRenderer&&levelGuideDuckScene&&levelGuideDuckCamera)levelGuideDuckRenderer.render(levelGuideDuckScene,levelGuideDuckCamera);
  if(!level1GuideDuckRAF)level1GuideDuckRAF=requestAnimationFrame(animateLevel1DuckGuide);
 });
}
function showLevelSelectScreen(){
 stopLevel1DuckGuide();
 hideLevel1InputUI();
 updateLevelSelectCards();updateLevelCoverImages();setupLevelGuideRoamer();
 const overlay=$('levelSelectOverlay'),curtain=$('suisuiTransitionCurtain');
 const isBooting=document.body.classList.contains('suisui-launching');
 if(!isBooting&&curtain)curtain.classList.add('active');
 overlay.classList.remove('leaving');overlay.dataset.transitioning='';overlay.classList.remove('boot-visible');
 overlay.classList.add('show');overlay.setAttribute('aria-hidden','false');
 requestAnimationFrame(()=>requestAnimationFrame(()=>{
  if(!isBooting&&curtain)requestAnimationFrame(()=>curtain.classList.remove('active'));
  // The frame-sequence pet listens for the unlock event and performs the only
  // celebration. Keep the legacy 3D guide inactive on the selection screen.
  levelGuidePendingUnlock=null;
 }));
}
async function initializeAdventureFlow(){
 loadAdventureProgress();
 // Reset the excavation world as well as the level-selection completion state.
 // This runs on every fresh launch/reload, before the player can enter a level.
 if(cameraRunning)stopCamera();
 currentLevel=1;
 document.body.classList.remove('level2','level3');
 $('level2HUD')?.style.setProperty('display','none');
 $('level3SceneOverlay')?.classList.remove('show','censer-finale','l3-environment-only');
 $('ritualFinishBack')?.classList.remove('show');
 $('level3RitualComplete')?.classList.remove('show');
 if(roomRoot){roomRoot.visible=false;ritualResetState(false);}
 if(typeof level3ResetRitualProgress==='function'&&level3Scene)level3ResetRitualProgress(false);
 resetGame(false);
 // Keep the opaque boot curtain over the game canvas while the two available scene
 // thumbnails are captured. The excavation scene is never exposed as a startup screen.
 captureInitialLevelCovers();
 await new Promise(resolve=>requestAnimationFrame(()=>requestAnimationFrame(resolve)));
 // Retry any thumbnail that was not drawable on the first frame before showing the map.
 try{if(!levelCoverSnapshots[1])captureTutorialCover(1);}catch(error){console.warn('Level 1 cover retry failed:',error)}
 try{if(!window.suisuiMobile&&!levelCoverSnapshots[2])captureLevel2OpenLidCover();}catch(error){console.warn('Level 2 cover retry failed:',error)}
 updateLevelCoverImages();
 const coverImages=(window.suisuiMobile?[1]:[1,2]).map(level=>$('levelCoverImage'+level)).filter(Boolean);
 const decodeAll=Promise.all(coverImages.map(img=>{
  if(img.complete&&img.naturalWidth>0)return Promise.resolve();
  if(typeof img.decode==='function')return img.decode().catch(()=>{});
  return new Promise(resolve=>{img.addEventListener('load',resolve,{once:true});img.addEventListener('error',resolve,{once:true});});
 }));
 await Promise.race([decodeAll,new Promise(resolve=>setTimeout(resolve,1400))]);
 showLevelSelectScreen();
 const splash=$('adventureBootSplash');
 // Reveal the map under the opaque splash, then dissolve the splash rather than
 // removing it instantly and exposing the excavation canvas for a frame.
 document.body.classList.remove('suisui-launching');
 if(splash){
  splash.classList.add('fade-out');
  setTimeout(()=>{splash.classList.remove('fade-out');splash.style.display='none';},720);
 }
}
function completeLevel1AndReturnToSelection(){
 // Checking in the action itself prevents bypassing the lock by invoking a hidden button.
 if(!isLevel1CollectionComplete()){
  const recovered=porcelainArtifacts.filter(item=>item.collected).length;
  toast(!duckAtPedestal?'Restore Suisui Duck before completing Level 01.':`Find all five porcelain treasures first (${recovered}/${PORCELAIN_ARTIFACT_COUNT}).`);
  updateLevel1CompletionUI();
  return;
 }
 if(!$('duckViewer')?.classList.contains('show'))return;
 completeAdventureLevel(1);awardSuisuiMuseumDuck();closeDuckViewer();$('discoveryModal').classList.remove('show');
 showLevelSelectScreen();toast('Level 01 complete · Level 02 is now unlocked');
}
function openLevelSelect(){
 if(currentLevel!==2){toast('Please complete Tutorial Level 2 first.');return;}
 // Reaching the finish page and choosing Continue marks the incense ritual as complete.
 completeAdventureLevel(2);
 captureTutorialCover(2);updateLevelCoverImages();
 window.closeSuisuiBedCutscene?.();
 $('ritualFinishBack').classList.remove('show');
 showLevelSelectScreen();
}
function closeLevelSelect(returnToFinish=true){
 // The adventure map is the mandatory front screen and cannot be dismissed.
 if(returnToFinish)$('ritualFinishBack').classList.add('show');
}
let levelTransitionBusy=false;
// The level selector now enters all three scenes directly. The former
// briefing overlays and their model-transfer handlers have been removed.

function chooseTutorialLevel(level){
 if(level>3){toast('The next adventure is coming soon.');return;}
 if(!Number.isInteger(level)||level<1||level>3){toast('This level is not available yet.');return;}
 if(level>adventureProgress.maxUnlockedLevel){toast(`Complete Level 0${level-1} to unlock this level.`);return;}
 window.__suisuiSelectedLevelForPet=level;
 if(levelTransitionBusy)return;
 levelTransitionBusy=true;stopLevelGuideDuck();stopLevel1DuckGuide();hideLevel1InputUI();
 const overlay=$('levelSelectOverlay'),curtain=$('suisuiTransitionCurtain');
 overlay.dataset.transitioning='1';overlay.classList.add('leaving');
 if(curtain)curtain.classList.add('active');
 // Let the map soften away before switching the active scene underneath it.
 window.setTimeout(async ()=>{
   if(level===3&&window.suisuiMobile&&!window.level3CustomGuideTemplate){if(curtain)curtain.dataset.loadingLevel='3';try{await loadLevel3CustomGuideModel();}catch(error){console.warn('Level 3 guide load failed:',error);}finally{if(curtain)delete curtain.dataset.loadingLevel;}}
   overlay.classList.remove('show','leaving','boot-visible');overlay.setAttribute('aria-hidden','true');
  try{
   if(level===1){
    // Enter the excavation straight from the level selector. The original
    // 3D Suisui Duck remains in the gameplay guide, without a briefing page.
    if(currentLevel===2)leaveLevel2(true);
    resetGame();
    if(typeof window.startLevel1DuckGuide==='function')window.startLevel1DuckGuide();
    resetLevel1InputModePrompt();
    toast('Choose how to play with Suisui Duck');
   }else if(level===2){
    // Enter the incense chamber immediately, with its existing guide visible.
    if(currentLevel!==2)enterLevel2();
    else{
     stopRitualHandControl();resetRitual();$('ritualHandPanel').hidden=true;resetLevel2ModeChoice();
     $('level2HUD').style.display='block';
     window.suisuiLevel2GuideStart?.();
    }
   }else if(level===3){
    // Enter the imperial courtyard directly. Its separate censer artifact
    // showcase is part of the game and remains unchanged.
    enterLevel3();
   }
  }catch(error){console.error('Could not switch to Level '+level+':',error);toast('Could not open scene. Try again.');}
  requestAnimationFrame(()=>requestAnimationFrame(()=>{
   if(curtain)curtain.classList.remove('active');
   window.setTimeout(()=>{levelTransitionBusy=false;overlay.dataset.transitioning='';},500);
  }));
 },340);
}

function enterLevel2(){
 if(window.suisuiLoadBedroomModule)window.suisuiLoadBedroomModule().catch(()=>{});
 if(!scene||!renderer){toast('Scene loading. Try again shortly.');return;}
 // Save the actual excavation view before its scene objects are hidden for Level 2.
 captureTutorialCover(1);updateLevelCoverImages();
 hideLevel1InputUI();closeDuckViewer();$('discoveryModal').classList.remove('show');$('ritualFinishBack').classList.remove('show');
 level1SceneSnapshot=scene.children.filter(o=>o!==roomRoot).map(o=>({object:o,visible:o.visible}));
 level1SceneBackground=scene.background;level1SceneFog=scene.fog;level1CameraPose={position:camera.position.clone(),quaternion:camera.quaternion.clone()};
 level1SceneSnapshot.forEach(s=>s.object.visible=false);
 scene.background=new THREE.Color('#454035');scene.fog=new THREE.Fog('#454035',30,76);
 // Move the viewer roughly 20% closer and aim slightly higher so the duck, herbs and incense fill the scene.
 camera.position.set(0,3.55,6.0);camera.lookAt(0,1.90,.05);camera.updateProjectionMatrix();
 currentLevel=2;
 if(!roomRoot)makeRitualRoom();else{roomRoot.visible=true;ritualResetState(true);}optimizeSceneMaterials(roomRoot);applySceneShadowQuality(roomRoot);
 ritualSetStep(0);document.body.classList.add('level2');const level1Dock=$('bottomDock');if(level1Dock){level1Dock.hidden=true;level1Dock.style.setProperty('display','none','important');} $('level2HUD').style.display='block';if(typeof window.suisuiLevel2GuideStart==='function')window.suisuiLevel2GuideStart();$('ritualHandPanel').hidden=true;$('ritualHandCursor').style.display='none';resize();
 $('ritualControlNote').textContent='';ritualUpdateGuideMarker();resetLevel2ModeChoice();
 toast('Level 2 · Choose your control method');
}
function leaveLevel2(silent=false){
 if(currentLevel!==2)return;ritualInputMode=null;document.body.classList.remove('level2-mode-gesture','level2-mode-mouse','level2-mode-pending');stopRitualHandControl();if(typeof window.suisuiLevel2GuideStop==='function')window.suisuiLevel2GuideStop();if(roomRoot)roomRoot.visible=false;
 if(level1SceneSnapshot)level1SceneSnapshot.forEach(s=>{if(s.object&&s.object.parent===scene)s.object.visible=s.visible});
 if(level1SceneBackground)scene.background=level1SceneBackground;if(level1SceneFog!==null)scene.fog=level1SceneFog;
 if(level1CameraPose){camera.position.copy(level1CameraPose.position);camera.quaternion.copy(level1CameraPose.quaternion);camera.updateProjectionMatrix()}
 currentLevel=1;document.body.classList.remove('level2');const level1Dock=$('bottomDock');if(level1Dock){level1Dock.hidden=false;level1Dock.style.removeProperty('display');} $('level2HUD').style.display='none';$('ritualFinishBack').classList.remove('show');$('ritualHandCursor').style.display='none';resize();if(!silent)toast('Back to excavation');
}
function ritualResetState(updateUI=true){
 ritualStep=0;ritualLidOpen=false;ritualSpicesAdded=false;ritualSpiceAddedCount=0;ritualIgnited=false;ritualBusy=false;ritualSpiceSelected=false;ritualIncenseSelected=false;ritualLidAnimation=null;ritualSpiceFlights=[];ritualIncenseFlight=null;ritualFistFrames=0;ritualFistReleaseFrames=0;ritualFistTriggered=false;ritualFistSmoothPoint=null;ritualSmokeSpawnTimer=0;ritualCompletionTimer=0;ritualBedCutsceneStarted=false;ritualDrag=null;ritualPointerDown=null;ritualHandPinching=false;
 if(ritualLidGroup){ritualLidGroup.position.set(RITUAL_LID_X_OFFSET,ritualLidBaseY(),0);ritualLidGroup.rotation.set(0,0,0);ritualLidGroup.visible=true}
 if(ritualHerbBed)ritualHerbBed.visible=false;
 ritualSpiceMeshes.forEach((m,i)=>{if(ritualSpiceHomes[i])m.position.copy(ritualSpiceHomes[i]);m.visible=true;m.userData.ritualUsed=false});
 if(ritualIncenseStick&&ritualIncenseStickHome){ritualIncenseStick.position.copy(ritualIncenseStickHome);ritualIncenseStick.visible=true}
 if(ritualFlameGroup)ritualFlameGroup.visible=false;if(ritualGlow)ritualGlow.intensity=0;
 for(const p of ritualSmokeParticles){if(p.sprite.parent)p.sprite.parent.remove(p.sprite);if(p.sprite.material)p.sprite.material.dispose()}ritualSmokeParticles=[];
 if($('ritualFinishBack'))$('ritualFinishBack').classList.remove('show');if(updateUI)ritualSetStep(0);
}
function resetRitual(){if(currentLevel!==2)return;ritualResetState(true);ritualNotice('The ritual has been reset. Start by opening the lid.');}
function ritualUpdateGuideMarker(now=performance.now()){
 if(!ritualGuideMarker||!roomRoot||ritualStep>=4||currentLevel!==2){if(ritualGuideMarker)ritualGuideMarker.visible=false;return}
 let target=new THREE.Vector3();
 if((ritualStep===0||ritualStep===3)&&ritualLidGroup){ritualLidGroup.updateMatrixWorld(true);target.copy(ritualLidGroup.getWorldPosition(target))}
 else if(ritualStep===1){if(ritualSpiceSelected)target.copy(getRitualCavityWorld(.13));else target.set(-1.62,RITUAL_TABLE_TOP+.30,.02)}
 else if(ritualStep===2){if(ritualIncenseSelected)target.copy(getRitualCavityWorld(.13));else if(ritualIncenseStick){ritualIncenseStick.updateMatrixWorld(true);target.copy(ritualIncenseStick.getWorldPosition(target)).add(new THREE.Vector3(0,.06,0))}else target.set(1.66,RITUAL_TABLE_TOP+.30,.05)}
 ritualGuideMarker.visible=true;const bob=.025*Math.sin(now*.0042);ritualGuideMarker.position.set(target.x,target.y+.10+bob,target.z);
 if(ritualGuideMarkerRing){const pulse=1+.07*Math.sin(now*.006);ritualGuideMarkerRing.scale.setScalar(pulse)}
 if(ritualGuideMarkerArrow){ritualGuideMarkerArrow.position.y=.19+.025*Math.sin(now*.005)}
}
let ritualGuideVoiceTimer=0;
let ritualGuideDefaultLine='';
let ritualInputMode=null; // null = waiting for the guide dialogue; mouse | gesture after selection
let ritualHandGeneration=0;
function ritualModeGuideLine(step=ritualStep,mode=ritualInputMode){
 if(mode===null)return "How would you like to play? Choose Mouse or Enable Gesture Recognition to begin our incense adventure!";
 const gesture=mode==='gesture';
 return [
  gesture?"Let's open Suisui Duck! Make a fist and move it over me to lift the lid.":"Let's open Suisui Duck! Click the lid to lift it gently.",
  gesture?"Great! Pinch to grab three pieces of aromatic herbs on the left, move them over the open vessel, then release.":"Great! Drag three pieces of aromatic herbs from the left into the open vessel.",
  gesture?"Now pinch to pick up the glowing charcoal on the right and move it into the vessel.":"Now drag the glowing charcoal from the right into the vessel.",
  gesture?"Almost done! Make a fist and move it over me again to close the lid.":"Almost done! Click the lid to put it back, then enjoy the fragrance."
 ][Math.min(3,Math.max(0,step))];
}
function resetLevel2ModeChoice(){
 ritualInputMode=null;
 document.body.classList.remove('level2-mode-mouse','level2-mode-gesture','level2-mode-pending','level2-mode-chosen');
 document.body.classList.add('level2-mode-pending');
 const buttons=$('level2ModeButtons'),menu=$('level2GuideModeMenu'),dock=$('level2ModeDock'),hotspot=$('level2GuideModeHotspot');
 if(menu&&buttons&&buttons.parentElement!==menu)menu.appendChild(buttons);
 if(dock){dock.hidden=true;dock.classList.remove('active');}
 if(menu)menu.hidden=false;
 if(buttons)buttons.hidden=false;
 if(hotspot){hotspot.setAttribute('aria-expanded','true');hotspot.hidden=true;}
 for(const id of ['level2ChooseMouse','level2ChooseGesture']){const el=$(id);if(el){el.classList.remove('selected');el.setAttribute('aria-pressed','false');}}
 ritualGuideDefaultLine=ritualModeGuideLine(0,null);
 const text=$('ritualStepText');if(text)text.textContent=ritualGuideDefaultLine;
 window.suisuiLevel2SpriteReset?.();
 const hand=$('ritualHandPanel');if(hand)hand.hidden=true;
 const cursor=$('ritualHandCursor');if(cursor)cursor.style.display='none';
}
function setLevel2InputMode(mode){
 if(currentLevel!==2||!['mouse','gesture'].includes(mode)||ritualStep>=4)return;
 const previous=ritualInputMode;
 ritualInputMode=mode;
 document.body.classList.remove('level2-mode-pending','level2-mode-mouse','level2-mode-gesture');
 document.body.classList.add('level2-mode-'+mode,'level2-mode-chosen');
 // Keep the existing, functional buttons inside Suisui's speech bubble instead of
 // moving them into the retired bottom-left dock. Hide until Suisui is clicked.
 const buttons=$('level2ModeButtons'),menu=$('level2GuideModeMenu'),dock=$('level2ModeDock'),hotspot=$('level2GuideModeHotspot');
 if(menu&&buttons&&buttons.parentElement!==menu)menu.appendChild(buttons);
 if(dock){dock.hidden=true;dock.classList.remove('active');}
 if(menu)menu.hidden=true;
 if(buttons)buttons.hidden=true;
 if(hotspot){hotspot.hidden=false;hotspot.setAttribute('aria-expanded','false');}
 for(const [id,value] of [['level2ChooseMouse','mouse'],['level2ChooseGesture','gesture']]){
  const button=$(id);if(button){button.classList.toggle('selected',mode===value);button.setAttribute('aria-pressed',String(mode===value));}
 }
 // Stop any current drag without committing its partially completed placement.
 if(ritualDrag){const d=ritualDrag;ritualDrag=null;if(d.mesh&&d.origin)d.mesh.position.copy(d.origin);}ritualPointerDown=null;
 ritualGuideDefaultLine=ritualModeGuideLine();
 clearTimeout(ritualGuideVoiceTimer);
 $('ritualStepText').textContent=ritualGuideDefaultLine;
 window.suisuiLevel2SpriteMode?.(mode,ritualGuideDefaultLine);
 if(mode==='gesture'){
  if(previous!=='gesture'||!ritualHandEnabled)startRitualHandControl();
 }else{
  if(ritualHandEnabled||ritualHandStream||ritualHandEngine)void stopRitualHandControl();
  else{$('ritualHandPanel').hidden=true;$('ritualHandCursor').style.display='none';}
 }
}
function initLevel2ModeButtons(){
 $('level2ChooseMouse')?.addEventListener('click',()=>setLevel2InputMode('mouse'));
 $('level2ChooseGesture')?.addEventListener('click',()=>setLevel2InputMode('gesture'));
 // Closing the camera preview is equivalent to switching back to Mouse.
 $('ritualHandStop')?.addEventListener('click',()=>{if(currentLevel===2&&ritualInputMode==='gesture')setLevel2InputMode('mouse');});
}

function ritualSetStep(step){
 clearTimeout(ritualGuideVoiceTimer);
 const previousRitualStep=ritualStep;
 ritualStep=step;
 const guide=document.querySelector('.ritualGuide'),controls=document.querySelector('.ritualControls');
 // Step 4 is a transition state, not a second completion screen. Remove the old
 // in-level ending panel and its buttons while the bedroom story plays. The one
 // completion dialog is revealed by the cutscene's finally block after playback.
 if(step>=4){
  // Keep the Level 2 guide on screen long enough to congratulate the completed final step.
  window.suisuiLevel2SpriteStep?.(step,previousRitualStep,"Wonderful! You've finished the incense ritual. Watch the fragrant smoke rise!");
  if(typeof window.suisuiLevel2SpriteFinale==='function')window.suisuiLevel2SpriteFinale();
  else{if(guide)guide.style.display='none';$('level2GuideCluster')?.classList.add('is-finished');if(typeof window.suisuiLevel2GuideStop==='function')window.suisuiLevel2GuideStop();}
  if(controls)controls.style.display='none';const level2Dock=$('level2ModeDock');if(level2Dock){level2Dock.hidden=true;level2Dock.classList.remove('active');}
  for(let i=1;i<=4;i++)$('ritualTrack'+i).style.width='100%';
  $('ritualControlNote').textContent='';
  if(ritualGuideMarker)ritualGuideMarker.visible=false;
  stopRitualHandControl();
  ritualUpdateGuideMarker();
  return;
 }
 if(guide)guide.style.display='';
 $('level2GuideCluster')?.classList.remove('is-finished');
 if(controls)controls.style.display='';
 if(document.body.classList.contains('level2')&&typeof window.suisuiLevel2GuideStart==='function')window.suisuiLevel2GuideStart();
 const content=[
  {
   title:'',
   text:ritualModeGuideLine(0),
   button:'Open Lid'
  },
  {
   title:'',
   text:ritualModeGuideLine(1),
   button:'Add Aromatics'
  },
  {
   title:'',
   text:ritualModeGuideLine(2),
   button:'Add Charcoal'
  },
  {
   title:'',
   text:ritualModeGuideLine(3),
   button:'Close Lid'
  }
 ];
 const c=content[THREE.MathUtils.clamp(step,0,3)];
 ritualGuideDefaultLine=c.text;
 $('ritualStepPill').textContent='';
 $('ritualStepTitle').textContent=c.title;
 $('ritualStepText').textContent=c.text;
 $('ritualTip').textContent='';
 $('ritualPrimaryBtn').textContent=c.button;
 $('ritualPrimaryBtn').disabled=ritualBusy;
 const progressFill=$('level2GuideProgressFill');if(progressFill)progressFill.style.width=(step*25)+'%';
 document.querySelectorAll('#level2HUD .ritualSteps .ritualStepTrack').forEach((track,i)=>{
  track.classList.toggle('done',step>i);
  track.classList.toggle('active',step===i);
 });
 for(let i=1;i<=4;i++)$('ritualTrack'+i).style.width=(step>=i?'100%':'0%');
 $('ritualControlNote').textContent='';
 ritualUpdateGuideMarker();
 window.suisuiLevel2SpriteStep?.(step,previousRitualStep,c.text);
}
/* All short hints are spoken by Suisui Duck in the existing guide bubble.
   The separate floating notice never appears. */
function ritualNotice(text){
 const notice=$('ritualNotice');
 if(notice){notice.classList.remove('show');notice.textContent='';}
 if(currentLevel!==2||ritualStep>=4)return;
 // While the guide is thanking the player, don't overwrite the paired celebration line.
 if(window.suisuiLevel2SpriteIsPraising?.())return;
 const raw=String(text||'');
 let line='';
 if(/reset/i.test(raw))line="Ready to try again? I'm right here! Let's open the lid together.";
 else if(/^Opening/i.test(raw))line="There we go! Let's lift the lid nice and gently.";
 else if(/^Closing/i.test(raw))line="Almost there! Let's set the lid back in place.";
 else if(/already added/i.test(raw))line="We have all the herbs we need! Let's move on to the charcoal.";
 else if(/Select herbs/i.test(raw))line="See the little herb dish on the left? Pick one up first, then bring it over the opening.";
 else if(/Herbs selected|Herb picked up|Herb released/i.test(raw))line="You've got it! Bring the herb over the opening and let it drop inside.";
 else if(/Adding herb/i.test(raw))line="Lovely! That herb is going right where it belongs.";
 else if(/^Herbs added/i.test(raw))line="Lovely work! The herbs are all inside. Now we just need a little warmth from the charcoal on the right.";
 else if(/more aromatic piece/i.test(raw)){
  const remaining=Math.max(1,Number.parseInt(raw,10)||1);
  line=`Nice! Just ${remaining} more ${remaining===1?'piece':'pieces'} to go. Let's bring ${remaining===1?'it':'them'} in from the left.`;
 }
 else if(/Select charcoal/i.test(raw))line="Let's pick up the glowing charcoal on the right first, then carry it to the opening.";
 else if(/Charcoal selected|Charcoal picked up|Charcoal released/i.test(raw))line="Careful, that's the warm charcoal! Bring it over the censer and let it drop inside.";
 else if(/Adding charcoal/i.test(raw))line="Perfect! The charcoal is on its way inside.";
 else if(/Charcoal is heating|Charcoal added/i.test(raw))line="That's it! The charcoal is gently warming the herbs. Let's close the lid and enjoy the fragrance.";
 else line=ritualGuideDefaultLine;
 const dialogue=$('ritualStepText');
 if(!dialogue)return;
 clearTimeout(ritualGuideVoiceTimer);
 dialogue.textContent=line;
 const atStep=ritualStep;
 ritualGuideVoiceTimer=setTimeout(()=>{
  if(currentLevel===2&&ritualStep===atStep&&document.body.classList.contains('level2')){
   dialogue.textContent=ritualGuideDefaultLine;
  }
 },3600);
}
function ritualUpdatePrimaryBusy(disabled){$('ritualPrimaryBtn').disabled=!!disabled}
function ritualPrimaryAction(){if(currentLevel!==2||ritualInputMode===null||ritualBusy)return;switch(ritualStep){case 0:openRitualLid();break;case 1:startRitualSpicePour();break;case 2:startRitualIgnition();break;case 3:closeRitualLid();break}}
function ritualAnimateLid(open,onDone){if(!ritualLidGroup)return;const fromPos=ritualLidGroup.position.clone(),fromRot=ritualLidGroup.rotation.clone();const toPos=open?new THREE.Vector3(.35+RITUAL_LID_X_OFFSET,ritualLidBaseY()+.29,.11):new THREE.Vector3(RITUAL_LID_X_OFFSET,ritualLidBaseY(),0);const toRot=open?new THREE.Euler(.12,0,-.62):new THREE.Euler(0,0,0);ritualLidAnimation={start:performance.now(),duration:760,fromPos,fromRot,toPos,toRot,onDone};ritualBusy=true;ritualUpdatePrimaryBusy(true)}
function openRitualLid(){if(currentLevel!==2||ritualStep!==0||ritualBusy)return;ritualLidOpen=true;ritualNotice('Opening…');ritualAnimateLid(true,()=>{ritualBusy=false;ritualSetStep(1);ritualUpdatePrimaryBusy(false)})}
function closeRitualLid(){if(currentLevel!==2||ritualStep!==3||ritualBusy||!ritualIgnited)return;ritualNotice('Closing…');ritualAnimateLid(false,()=>{ritualLidOpen=false;ritualBusy=false;ritualCompletionTimer=0;ritualSetStep(4);ritualUpdatePrimaryBusy(false);ritualNotice('Fragrant smoke is rising.')})}
function getRitualCavityWorld(offset=0){if(!ritualDuck)return new THREE.Vector3();ritualDuck.updateMatrixWorld(true);return ritualDuck.localToWorld(new THREE.Vector3(0,ritualOpeningY+.04+offset,0))}
function startRitualSpicePour(selectedMesh=null){
 if(currentLevel!==2||ritualStep!==1||ritualBusy)return;
 const available=ritualSpiceMeshes.filter(m=>m.visible&&!m.userData.ritualUsed);
 const chosen=selectedMesh?[selectedMesh]:available.slice(0,Math.max(1,3-ritualSpiceAddedCount));
 if(!chosen.length){ritualNotice('Herbs already added.');return;}
 ritualBusy=true;ritualSpiceSelected=false;ritualSetStep(1);$('ritualStepText').textContent="Here come the herbs! Let's tuck them gently into the censer.";$('ritualPrimaryBtn').textContent='Adding…';ritualUpdatePrimaryBusy(true);
 const target=getRitualCavityWorld(.06),now=performance.now();ritualSpiceFlights=[];
 chosen.forEach((m,i)=>{const start=m.position.clone();const end=target.clone().add(new THREE.Vector3((Math.random()-.5)*.10,.012+(i%3)*.008,(Math.random()-.5)*.08));ritualSpiceFlights.push({mesh:m,from:start,to:end,start:now+i*110,duration:560,done:false})});
}
function startRitualIgnition(){if(currentLevel!==2||ritualStep!==2||ritualBusy||!ritualSpicesAdded)return;ritualBusy=true;ritualIncenseSelected=false;$('ritualStepText').textContent="Great! The charcoal is moving into the censer now.";$('ritualPrimaryBtn').textContent='Adding…';ritualUpdatePrimaryBusy(true);ritualIncenseFlight={from:ritualIncenseStick.position.clone(),to:getRitualCavityWorld(.085).add(new THREE.Vector3(.015,.01,.015)),start:performance.now(),duration:760,placed:false}}
function activateRitualFlame(){ritualIgnited=true;if(ritualFlameGroup){const c=getRitualCavityWorld(.08);ritualFlameGroup.position.copy(c);ritualFlameGroup.visible=true}if(ritualGlow){ritualGlow.position.copy(getRitualCavityWorld(.08));ritualGlow.intensity=1.05}ritualSmokeSpawnTimer=0;ritualSetStep(3);ritualBusy=true;ritualUpdatePrimaryBusy(true);ritualNotice('Charcoal is heating the herbs.')}
function ritualActionAt(action){if(currentLevel!==2||!action||ritualBusy)return;
 if(ritualStep===0){if(action==='lid'||action==='duckBody')openRitualLid();return}
 if(ritualStep===1){if(action==='spiceBowl'||action==='spice'){ritualSpiceSelected=true;ritualUpdateGuideMarker();ritualNotice('Herbs selected. Bring them to the opening.');return}if(action==='cavity'){if(ritualSpiceSelected)startRitualSpicePour();else ritualNotice('Select herbs from the left dish.');return}return}
 if(ritualStep===2){if(action==='charcoal'){ritualIncenseSelected=true;ritualUpdateGuideMarker();ritualNotice('Charcoal selected. Bring it to the opening.');return}if(action==='cavity'){if(ritualIncenseSelected)startRitualIgnition();else ritualNotice('Select charcoal from the right brazier.');return}return}
 if(ritualStep===3){if(action==='lid'||action==='duckBody')closeRitualLid();}
}
function ritualExpandedPickupAt(clientX,clientY){
 if(!roomRoot||!camera||!canvas)return null;
 const rect=canvas.getBoundingClientRect();if(!rect.width||!rect.height)return null;
 let candidates=[];
 const project=(object)=>{
  object.updateWorldMatrix(true,false);
  // Imported GLB roots may have an offset origin. Hit-test the visible bounds centre.
  const bounds=new THREE.Box3().setFromObject(object);
  const world=bounds.isEmpty()?object.getWorldPosition(new THREE.Vector3()):bounds.getCenter(new THREE.Vector3());
  const ndc=world.clone().project(camera);
  if(ndc.z< -1||ndc.z>1)return null;
  return {world,x:rect.left+(ndc.x+1)*.5*rect.width,y:rect.top+(1-ndc.y)*.5*rect.height};
 };
 // Large forgiving screen-space targets make individual leaves and the ember
 // easy to grab with either the mouse or the hand cursor, even when partially occluded.
 const handPickup=ritualInputMode==='gesture'&&ritualHandEnabled;
 if(ritualStep===1){
  const radius=handPickup?Math.max(88,Math.min(rect.width,rect.height)*.115):Math.max(50,Math.min(rect.width,rect.height)*.065);
  for(const mesh of ritualSpiceMeshes){
   if(!mesh||!mesh.visible||mesh.userData.ritualUsed)continue;
   const p=project(mesh);if(!p)continue;
   const distance=Math.hypot(clientX-p.x,clientY-p.y);
   if(distance<=radius)candidates.push({action:'spice',object:mesh,point:{point:p.world},distance});
  }
 }
 if(ritualStep===2&&ritualIncenseStick&&ritualIncenseStick.visible){
  const radius=handPickup?Math.max(98,Math.min(rect.width,rect.height)*.125):Math.max(58,Math.min(rect.width,rect.height)*.078);
  const p=project(ritualIncenseStick);
  if(p){const distance=Math.hypot(clientX-p.x,clientY-p.y);if(distance<=radius)candidates.push({action:'charcoal',object:ritualIncenseStick,point:{point:p.world},distance});}
 }
 candidates.sort((a,b)=>a.distance-b.distance);
 return candidates[0]||null;
}
function ritualHitActionsAt(clientX,clientY){
 if(!roomRoot||!raycaster||!camera)return[];
 const rect=canvas.getBoundingClientRect();
 if(clientX<rect.left||clientX>rect.right||clientY<rect.top||clientY>rect.bottom)return[];
 pointerNdc.set(((clientX-rect.left)/rect.width)*2-1,-((clientY-rect.top)/rect.height)*2+1);
 raycaster.setFromCamera(pointerNdc,camera);
 const hits=raycaster.intersectObject(roomRoot,true),actions=[];
 for(const h of hits){let o=h.object;while(o&&o!==roomRoot){if(o.userData?.ritualAction){actions.push({action:o.userData.ritualAction,object:o,point:h.point});break}o=o.parent}}
 const expanded=ritualExpandedPickupAt(clientX,clientY);
 if(expanded)return [expanded,...actions];
 return actions;
}
function ritualHitActionAt(clientX,clientY){return ritualHitActionsAt(clientX,clientY)[0]||null}
function ritualClientRay(clientX,clientY){
 const rect=canvas.getBoundingClientRect();
 pointerNdc.set(((clientX-rect.left)/rect.width)*2-1,-((clientY-rect.top)/rect.height)*2+1);
 raycaster.setFromCamera(pointerNdc,camera);
 return raycaster.ray;
}
function beginRitualFreeDrag(kind,mesh,hit,clientX,clientY){
 // Anchor the drag to the visible geometry rather than a possibly offset GLB origin.
 // Keep the original cursor-to-object offset so pickup never snaps or kicks the model.
 mesh.updateWorldMatrix(true,false);
 const worldOrigin=mesh.getWorldPosition(new THREE.Vector3());
 const bounds=new THREE.Box3().setFromObject(mesh);
 const visualCenter=bounds.isEmpty()?worldOrigin.clone():bounds.getCenter(new THREE.Vector3());
 const originToCenter=visualCenter.clone().sub(worldOrigin);
 const normal=camera.getWorldDirection(new THREE.Vector3()).normalize();
 const plane=new THREE.Plane().setFromNormalAndCoplanarPoint(normal,visualCenter);
 const ray=ritualClientRay(clientX,clientY);
 const anchor=ray.intersectPlane(plane,new THREE.Vector3())||hit?.point?.clone?.()||visualCenter.clone();
 const offset=visualCenter.clone().sub(anchor);
 ritualDrag={kind,mesh,origin:mesh.position.clone(),startX:clientX,startY:clientY,lastX:clientX,lastY:clientY,moved:false,plane,offset,worldCenter:visualCenter.clone(),originToCenter};
}
function ritualPointerDownAt(clientX,clientY,pickupOnly=false){
 if(currentLevel!==2||ritualInputMode===null||ritualBusy)return false;
 ritualPointerDown={x:clientX,y:clientY,moved:false};
 const hit=ritualHitActionAt(clientX,clientY);if(!hit)return false;
 const action=hit.action,obj=hit.object;
 if(ritualStep===1&&action==='spice'&&obj?.visible&&!obj.userData.ritualUsed){
  beginRitualFreeDrag('spice',obj,hit,clientX,clientY);ritualSpiceSelected=true;ritualUpdateGuideMarker();
  setRitualHandStatus('Aromatic piece picked up · bring it close to Suisui Duck and it will enter automatically.');return true;
 }
 if(ritualStep===2&&action==='charcoal'&&ritualIncenseStick?.visible){
  beginRitualFreeDrag('charcoal',ritualIncenseStick,hit,clientX,clientY);ritualIncenseSelected=true;ritualUpdateGuideMarker();
  setRitualHandStatus('Glowing charcoal picked up · bring it close to Suisui Duck and it will enter automatically.');return true;
 }
 if(pickupOnly)return false;
 ritualActionAt(action);
 return false;
}
function ritualGetCavityScreenPoint(){
 if(!ritualDuck||!camera||!canvas)return null;
 const rect=canvas.getBoundingClientRect();if(!rect.width||!rect.height)return null;
 const world=getRitualCavityWorld(.10),ndc=world.project(camera);
 if(ndc.z< -1||ndc.z>1)return null;
 return {x:rect.left+(ndc.x+1)*.5*rect.width,y:rect.top+(1-ndc.y)*.5*rect.height,rect};
}
function ritualIsOverCavity(clientX,clientY){
 const p=ritualGetCavityScreenPoint();if(!p)return false;
 // Generous target covers the mouth/opening and the immediate area around the duck.
 const radius=Math.max(108,Math.min(p.rect.width,p.rect.height)*.14);
 return Math.hypot(clientX-p.x,clientY-p.y)<=radius;
}
function ritualGetLidGestureScreenPoint(){
 if(!ritualLidGroup||!camera||!canvas)return null;
 const rect=canvas.getBoundingClientRect();if(!rect.width||!rect.height)return null;
 // The guide marker is positioned over the actual lid. Prefer that exact visible
 // target so the hand hit-area and the instruction no longer point to different places.
 let world=new THREE.Vector3();
 if(ritualGuideMarker&&ritualGuideMarker.visible){
  ritualGuideMarker.updateWorldMatrix(true,false);
  world=ritualGuideMarker.getWorldPosition(world);
 }else{
  ritualLidGroup.updateWorldMatrix(true,false);
  world=ritualLidGroup.getWorldPosition(world);
  world.y+=.10;
 }
 const ndc=world.project(camera);
 if(ndc.z< -1||ndc.z>1)return null;
 return {x:rect.left+(ndc.x+1)*.5*rect.width,y:rect.top+(1-ndc.y)*.5*rect.height,rect};
}
function ritualIsOverLidGestureTarget(clientX,clientY){
 const p=ritualGetLidGestureScreenPoint();if(!p)return false;
 // A slightly forgiving radius accounts for the physical size of the lid and
 // small hand-landmark errors without requiring pixel-perfect positioning.
 const radius=Math.max(118,Math.min(p.rect.width,p.rect.height)*.17);
 return Math.hypot(clientX-p.x,clientY-p.y)<=radius;
}
function ritualIsOverLidOrCavity(clientX,clientY){
 // Accept both the lid itself (the visible guide target) and the vessel opening.
 // The latter remains a convenient fallback when the lid partially occludes the marker.
 return ritualIsOverLidGestureTarget(clientX,clientY)||ritualIsOverCavity(clientX,clientY);
}
function ritualTryAutoInsertDraggedItem(clientX,clientY){
 const d=ritualDrag;if(!d||!d.moved||ritualBusy||!ritualIsOverCavity(clientX,clientY))return false;
 ritualDrag=null;ritualPointerDown=null;
 if(d.kind==='spice'&&ritualStep===1){ritualNotice('Adding herb…');startRitualSpicePour(d.mesh);return true;}
 if(d.kind==='charcoal'&&ritualStep===2){ritualNotice('Adding charcoal…');startRitualIgnition();return true;}
 return false;
}
function ritualPointerMoveAt(clientX,clientY){
 if(currentLevel!==2||!Number.isFinite(clientX)||!Number.isFinite(clientY))return;
 const cursor=$('ritualHandCursor');
 if(cursor&&ritualHandEnabled){
  // A compositor transform avoids layout work for each intermediate hand frame.
  // The fixed fullscreen Level 2 HUD has its origin at the viewport top-left.
  cursor.style.transform=`translate3d(${clientX}px,${clientY}px,0) translate(-50%,-50%)`;
  cursor.style.display='block';
 }
 if(!ritualDrag||ritualBusy)return;
 const d=ritualDrag;
 d.lastX=clientX;d.lastY=clientY;

 // Do not move the object in response to the tiny cursor shift that often
 // happens while the thumb and index finger are closing. Wait for a deliberate
 // hand movement, then rebase the drag plane at the object's CURRENT position.
 // This prevents the first drag frame from snapping the GLB toward the cursor.
 if(!d.moved){
  const pickupDeadZone=window.suisuiMobile?4:7;
  const dist=Math.hypot(clientX-d.startX,clientY-d.startY);
  if(dist<pickupDeadZone)return;
  d.mesh.updateWorldMatrix(true,false);
  const worldOrigin=d.mesh.getWorldPosition(new THREE.Vector3());
  const bounds=new THREE.Box3().setFromObject(d.mesh);
  const visualCenter=bounds.isEmpty()?worldOrigin.clone():bounds.getCenter(new THREE.Vector3());
  const normal=camera.getWorldDirection(new THREE.Vector3()).normalize();
  d.plane=new THREE.Plane().setFromNormalAndCoplanarPoint(normal,visualCenter);
  const rebaseRay=ritualClientRay(clientX,clientY);
  const rebaseAnchor=rebaseRay.intersectPlane(d.plane,new THREE.Vector3())||visualCenter.clone();
  d.offset=visualCenter.clone().sub(rebaseAnchor);
  d.worldCenter=visualCenter.clone();
  d.originToCenter=visualCenter.clone().sub(worldOrigin);
  d.startX=clientX;d.startY=clientY;
  d.moved=true;
  if(ritualPointerDown)ritualPointerDown.moved=true;
  // Keep the item exactly where it was on the rebase frame. It begins following
  // the pointer on the next frame, with the cursor-to-object offset preserved.
  return;
 }
 if(ritualPointerDown)ritualPointerDown.moved=true;
 const ray=ritualClientRay(clientX,clientY),worldPosition=new THREE.Vector3();
 let hasPosition=!!(d.plane&&ray.intersectPlane(d.plane,worldPosition));
 if(hasPosition){worldPosition.add(d.offset);}
 else{
  // Numerical fallback: continue tracking in camera-right / camera-up space
  // rather than freezing the object when a ray grazes the drag plane.
  const rect=canvas.getBoundingClientRect(),height=Math.max(1,rect.height);
  const cameraDistance=camera.position.distanceTo(d.worldCenter);
  const worldPerPixel=2*cameraDistance*Math.tan(THREE.MathUtils.degToRad(camera.fov*.5))/height;
  const right=new THREE.Vector3(1,0,0).applyQuaternion(camera.quaternion).normalize();
  const up=new THREE.Vector3(0,1,0).applyQuaternion(camera.quaternion).normalize();
  worldPosition.copy(d.worldCenter).addScaledVector(right,(clientX-d.startX)*worldPerPixel).addScaledVector(up,-(clientY-d.startY)*worldPerPixel);
  hasPosition=true;
 }
 if(hasPosition){
  // Convert the tracked visual centre back to the object's transform origin.
  if(d.originToCenter)worldPosition.sub(d.originToCenter);
  const parent=d.mesh.parent;
  if(parent){parent.updateWorldMatrix(true,false);parent.worldToLocal(worldPosition);}
  d.mesh.position.copy(worldPosition);
 }
 // Insertion is proximity-based: no pixel-perfect release on the tiny lid opening.
 ritualTryAutoInsertDraggedItem(clientX,clientY);
}
function ritualPointerUpAt(clientX,clientY){
 if(currentLevel!==2)return;
 const d=ritualDrag;if(!d){ritualPointerDown=null;return;}
 const x=Number.isFinite(clientX)?clientX:(d.lastX??d.startX),y=Number.isFinite(clientY)?clientY:(d.lastY??d.startY);
 if(d.moved&&ritualIsOverCavity(x,y)){
  ritualDrag=null;ritualPointerDown=null;
  if(d.kind==='spice'&&ritualStep===1){ritualNotice('Adding herb…');startRitualSpicePour(d.mesh);return;}
  if(d.kind==='charcoal'&&ritualStep===2){ritualNotice('Adding charcoal…');startRitualIgnition();return;}
 }else if(d.moved){
  if(d.kind==='spice'){ritualSpiceSelected=true;ritualNotice('Herb released. Bring it to the opening.');}
  else{ritualIncenseSelected=true;ritualNotice('Charcoal released. Bring it to the opening.');}
 }else{
  if(d.kind==='spice'){ritualSpiceSelected=true;ritualUpdateGuideMarker();ritualNotice('Herb picked up. Bring it to the opening.');}
  if(d.kind==='charcoal'){ritualIncenseSelected=true;ritualUpdateGuideMarker();ritualNotice('Charcoal picked up. Bring it to the opening.');}
 }
 ritualDrag=null;ritualPointerDown=null;
}
function updateRitualObjectLabels(){
 const spiceLabel=$('ritualSpiceLabel'),charcoalLabel=$('ritualCharcoalLabel');
 if(!spiceLabel||!charcoalLabel)return;
 const hide=()=>{spiceLabel.style.opacity='0';charcoalLabel.style.opacity='0';};
 if(currentLevel!==2||!roomRoot||!roomRoot.visible||!camera||!renderer){hide();return;}
 const rect=renderer.domElement?.getBoundingClientRect?.();
 if(!rect||rect.width<2||rect.height<2){hide();return;}
 camera.updateMatrixWorld(true);roomRoot.updateMatrixWorld(true);
 const projectLabel=(element,anchor,available)=>{
  if(!available||!anchor){element.style.opacity='0';return;}
  const world=anchor.getWorldPosition(new THREE.Vector3());
  const projected=world.project(camera);
  if(!Number.isFinite(projected.x)||!Number.isFinite(projected.y)||projected.z< -1||projected.z>1||projected.x< -1.15||projected.x>1.15||projected.y< -1.15||projected.y>1.15){element.style.opacity='0';return;}
  const x=rect.left+(projected.x*.5+.5)*rect.width;
  const y=rect.top+(-projected.y*.5+.5)*rect.height;
  element.style.left=`${x.toFixed(1)}px`;element.style.top=`${y.toFixed(1)}px`;element.style.opacity='1';
 };
 const spiceAvailable=ritualSpiceAddedCount<3&&ritualSpiceMeshes.some(mesh=>mesh.visible&&!mesh.userData.ritualUsed);
 const charcoalAvailable=!!(ritualIncenseStick&&ritualIncenseStick.visible&&!ritualIgnited&&ritualStep<=2);
 projectLabel(spiceLabel,ritualSpiceLabelAnchor,spiceAvailable);
 projectLabel(charcoalLabel,ritualCharcoalLabelAnchor,charcoalAvailable);
}
function updateRitualScene(dt,now){if(!roomRoot||!roomRoot.visible)return;ritualUpdateGuideMarker(now);updateRitualObjectLabels();
 if(ritualLidAnimation){const a=ritualLidAnimation,t=THREE.MathUtils.clamp((now-a.start)/a.duration,0,1),e=t*t*(3-2*t);ritualLidGroup.position.lerpVectors(a.fromPos,a.toPos,e);ritualLidGroup.rotation.set(a.fromRot.x+(a.toRot.x-a.fromRot.x)*e,a.fromRot.y+(a.toRot.y-a.fromRot.y)*e,a.fromRot.z+(a.toRot.z-a.fromRot.z)*e);if(t>=1){ritualLidAnimation=null;if(a.onDone)a.onDone()}}
 if(ritualSpiceFlights.length){let pending=false;for(const f of ritualSpiceFlights){if(f.done)continue;if(now<f.start){pending=true;continue}const t=THREE.MathUtils.clamp((now-f.start)/f.duration,0,1),e=t*t*(3-2*t);f.mesh.position.lerpVectors(f.from,f.to,e);f.mesh.position.y+=Math.sin(t*Math.PI)*.23;if(t>=1){f.done=true;f.mesh.visible=false;f.mesh.userData.ritualUsed=true;ritualSpiceAddedCount++;}else pending=true}if(!pending){ritualSpiceFlights=[];ritualBusy=false;if(ritualHerbBed)ritualHerbBed.visible=true;if(ritualSpiceAddedCount>=3){ritualSpicesAdded=true;ritualSetStep(2);ritualUpdatePrimaryBusy(false);ritualNotice('Herbs added. Add charcoal.')}else{ritualSetStep(1);ritualUpdatePrimaryBusy(false);ritualNotice(`${3-ritualSpiceAddedCount} more aromatic piece${3-ritualSpiceAddedCount===1?'':'s'} needed. Drag each piece from the dish into the opening.`)}}}
 if(ritualIncenseFlight){const f=ritualIncenseFlight;if(now>=f.start){const t=THREE.MathUtils.clamp((now-f.start)/f.duration,0,1),e=t*t*(3-2*t);ritualIncenseStick.position.lerpVectors(f.from,f.to,e);ritualIncenseStick.position.y+=Math.sin(t*Math.PI)*.12;if(t>=1){ritualIncenseStick.position.copy(f.to);ritualIncenseFlight=null;activateRitualFlame();ritualBusy=false;ritualUpdatePrimaryBusy(false);ritualNotice('Charcoal added. Close the lid.')}}}
 if(ritualIncenseStick?.userData?.coalLight){ritualIncenseStick.userData.coalLight.intensity=.43+.13*Math.sin(now*.008)+.05*Math.sin(now*.019);if(ritualIncenseStick.userData.coalHotMaterial)ritualIncenseStick.userData.coalHotMaterial.emissiveIntensity=.92+.20*Math.sin(now*.009)}
 if(ritualIgnited&&ritualGlow){ritualGlow.intensity=ritualStep>=3?(.9+.25*Math.sin(now*.012)):1.45;if(ritualFlameGroup&&ritualFlameGroup.visible){ritualFlameGroup.scale.y=.88+.16*Math.sin(now*.013);ritualFlameGroup.rotation.y=Math.sin(now*.008)*.12}}
 if(ritualIgnited){ritualSmokeSpawnTimer-=dt;if(ritualSmokeSpawnTimer<=0){ritualSmokeSpawnTimer=.095;spawnRitualSmoke(now)}for(let i=ritualSmokeParticles.length-1;i>=0;i--){const p=ritualSmokeParticles[i];p.life-=dt;p.age+=dt;p.sprite.position.addScaledVector(p.velocity,dt);p.velocity.x+=Math.sin(now*.0014+p.seed)*.018*dt;p.velocity.z+=Math.cos(now*.0012+p.seed)*.014*dt;const k=THREE.MathUtils.clamp(p.life/p.maxLife,0,1);p.sprite.material.opacity=k*.52;p.sprite.scale.setScalar(p.size*(1+(1-k)*2.8));if(p.life<=0){roomRoot.remove(p.sprite);p.sprite.material.dispose();ritualSmokeParticles.splice(i,1)}}}
 if(ritualStep===4){ritualCompletionTimer+=dt;if(ritualCompletionTimer>=3.9&&!ritualBedCutsceneStarted){ritualBedCutsceneStarted=true;(async()=>{try{const playBedroom=await waitForBedroomCutsceneModule();await playBedroom();}catch(error){console.error('Suisui Duck bedroom cutscene failed:',error);const overlay=$('suisuiBedCutscene');if(overlay){overlay.classList.remove('active');overlay.style.transition='none';overlay.style.opacity='1';overlay.setAttribute('aria-hidden','true');const fade=document.getElementById('suisuiBedCutsceneFade');if(fade){fade.style.transition='none';fade.style.opacity='1'}}toast('Bedroom animation could not start: '+(error?.message||'unknown error'));}finally{
   // The Level 2 completion page is deliberately revealed only after the bedroom
   // story has finished and its final black frame is in place (or after a load failure).
   $('ritualFinishBack').classList.add('show');
  }})();}}
}
function spawnRitualSmoke(now){if(!ritualDuck||!roomRoot)return;ritualDuck.updateMatrixWorld(true);let local;if(ritualStep>=4||!ritualLidOpen)local=ritualBeakLocal.clone();else local=new THREE.Vector3(0,ritualOpeningY+.12,0);const origin=ritualDuck.localToWorld(local);if(ritualStep>=4||!ritualLidOpen){origin.y+=.02;origin.x+=(Math.random()-.5)*.035}else{origin.y+=.01;origin.x+=(Math.random()-.5)*.10;origin.z+=(Math.random()-.5)*.08}
 const sprite=new THREE.Sprite(new THREE.SpriteMaterial({map:ritualSmokeMap(),color:'#e4dfd3',transparent:true,opacity:.52,depthWrite:false,blending:THREE.NormalBlending,fog:true}));sprite.position.copy(origin);const size=.09+Math.random()*.10,life=1.15+Math.random()*.95;sprite.scale.set(size,size*1.2,1);roomRoot.add(sprite);ritualSmokeParticles.push({sprite,life,maxLife:life,age:0,size,seed:Math.random()*6.28,velocity:new THREE.Vector3((Math.random()-.5)*.13,.19+Math.random()*.13,(Math.random()-.5)*.10)})}
function startRitualHandControl(){
 if(currentLevel!==2||ritualHandEnabled)return;
 if(!navigator.mediaDevices?.getUserMedia){$('ritualHandPanel').hidden=false;setRitualHandStatus('Camera unavailable. Use HTTPS and allow access, or choose Mouse below.');return;}
 ritualHandEnabled=true;const generation=++ritualHandGeneration;$('ritualHandPanel').hidden=false;$('ritualHandBtn').textContent='Stop Hand Control';setRitualHandStatus('Loading…');$('ritualHandCursor').style.display='none';
 ritualHandLastInferenceAt=0;ritualHandPinchOnFrames=0;ritualHandPinchOffFrames=0;ritualHandLostFrames=0;ritualHandSmoothedPoint=null;ritualHandGripBasis=null;ritualHandVisualPoint=null;ritualHandVisualAt=0;ritualHandVStartAt=0;ritualHandVTriggered=false;ritualHandLastStatus='';
 ritualFistFrames=0;ritualFistReleaseFrames=0;ritualFistTriggered=false;ritualFistSmoothPoint=null;
 (async()=>{try{
  const isActive=()=>ritualHandEnabled&&ritualInputMode==='gesture'&&currentLevel===2&&generation===ritualHandGeneration;
  const version='0.4.1675469240';
  const candidates=[
   `https://cdn.jsdelivr.net/npm/@mediapipe/hands@${version}/hands.js`,
   `https://unpkg.com/@mediapipe/hands@${version}/hands.js`,
   'https://cdn.jsdelivr.net/npm/@mediapipe/hands/hands.js'
  ];
  if(!window.Hands){const loadedUrl=await loadFirst(candidates);if(!isActive())return;ritualHandAssetsBase=loadedUrl.slice(0,loadedUrl.lastIndexOf('/')+1);}
  if(!window.Hands)throw new Error('The hand-tracking library did not initialize.');
  if(!ritualHandAssetsBase)ritualHandAssetsBase=`https://cdn.jsdelivr.net/npm/@mediapipe/hands@${version}/`;
  if(!isActive())return;ritualHandEngine=new window.Hands({locateFile:file=>ritualHandAssetsBase+file});
  ritualHandEngine.setOptions({maxNumHands:1,modelComplexity:0,minDetectionConfidence:.62,minTrackingConfidence:.58});
  ritualHandEngine.onResults(handleRitualHandResults);
  // A moderate camera resolution and throttled inference reduce load and keep the preview stable.
  const requestedStream=await navigator.mediaDevices.getUserMedia({video:{width:{ideal:480},height:{ideal:360},frameRate:{ideal:30,max:30},facingMode:'user'},audio:false});
  if(!isActive()){requestedStream.getTracks().forEach(t=>t.stop());return;}ritualHandStream=requestedStream;
  const v=$('ritualHandVideo');v.muted=true;v.playsInline=true;v.autoplay=true;v.srcObject=ritualHandStream;await v.play();
  if(!isActive())return;
  setRitualHandStatus('Camera ready. Make a fist over Suisui Duck to move the lid; pinch to grab items.');
  ritualHandLoop();
 }catch(e){
  if(generation!==ritualHandGeneration||ritualInputMode!=='gesture'||currentLevel!==2)return;
  console.error('Hand control failed:',e);
  ritualHandEnabled=false;cancelAnimationFrame(ritualHandRAF);
  if(ritualHandStream){ritualHandStream.getTracks().forEach(t=>t.stop());ritualHandStream=null;}
  const v=$('ritualHandVideo');if(v)v.srcObject=null;
  if(ritualHandEngine){try{await ritualHandEngine.close()}catch{}ritualHandEngine=null;}
  setRitualHandStatus('Gesture recognition unavailable. Check camera access, or switch to Mouse below.');
  $('ritualHandBtn').textContent='Hand Control';
 }
 })();
}
async function stopRitualHandControl(){
 
 ++ritualHandGeneration;ritualHandEnabled=false;cancelAnimationFrame(ritualHandRAF);ritualHandPinching=false;ritualHandPinchOnFrames=0;ritualHandPinchOffFrames=0;ritualHandVStartAt=0;ritualHandVTriggered=false;
 ritualFistFrames=0;ritualFistReleaseFrames=0;ritualFistTriggered=false;ritualFistSmoothPoint=null;$('ritualHandCursor')?.classList.remove('fist');
 // Stopping the camera cancels a held drag safely instead of accidentally completing a drop.
 if(ritualDrag){const d=ritualDrag;ritualDrag=null;if(d.mesh&&d.origin)d.mesh.position.copy(d.origin);}ritualPointerDown=null;
 ritualHandLastPoint=null;ritualHandSmoothedPoint=null;ritualHandGripBasis=null;ritualHandVisualPoint=null;ritualHandVisualAt=0;$('ritualHandCursor').style.display='none';$('ritualHandPanel').hidden=true;$('ritualHandBtn').textContent='Hand Control';
 if(ritualHandStream){ritualHandStream.getTracks().forEach(t=>t.stop());ritualHandStream=null;}
 const v=$('ritualHandVideo');if(v){v.pause();v.srcObject=null;}
 if(ritualHandEngine){try{await ritualHandEngine.close()}catch{}ritualHandEngine=null;}
 if(ritualHandCtx)ritualHandCtx.clearRect(0,0,640,480);ritualHandProcessing=false;ritualHandLostFrames=0;ritualHandLastStatus='';
}
function ritualHandLoop(now=performance.now()){
 if(!ritualHandEnabled)return;
 const v=$('ritualHandVideo');
 if(v&&v.readyState>=2&&ritualHandEngine&&!ritualHandProcessing&&now-ritualHandLastInferenceAt>=ritualHandInferenceInterval){
  ritualHandProcessing=true;ritualHandLastInferenceAt=now;
  // Do not await inference inside the animation frame. A single in-flight
  // request prevents queueing stale frames while the visual pointer keeps moving.
  Promise.resolve().then(()=>ritualHandEngine.send({image:v}))
   .catch(e=>{if(ritualHandEnabled){console.warn('Hand tracking frame failed:',e);setRitualHandStatus('Tracking hiccup. Keep the hand in view.');}})
   .finally(()=>{ritualHandProcessing=false;});
 }
 if(ritualHandEnabled)ritualHandRAF=requestAnimationFrame(ritualHandLoop);
}
function setRitualHandStatus(text){
  if(text===ritualHandLastStatus)return;
  ritualHandLastStatus=text;
  const el=$('ritualHandStatus');if(!el)return;
  const t=String(text||'').toLowerCase();
  let state='ready',short='Ready';
  if(/unavailable|failed|denied|error|access|https/.test(t)){state='error';short='Error';}
  else if(/loading|initializ|starting/.test(t)){state='loading';short='Loading';}
  else if(/not detected|no hand|lost/.test(t)){state='idle';short='No hand';}
  else if(/hiccup/.test(t)){state='loading';short='Tracking';}
  else if(/fist/.test(t)){state=/active|opening|closing|detected/.test(t)?'active':'ready';short='Fist';}
  else if(/almost grabbing/.test(t)){state='ready';short='Pinch';}
  else if(/active|grabbing/.test(t)){state='active';short='Grabbing';}
  else if(/released|dropped/.test(t)){state='ready';short='Released';}
  else if(/off|stop/.test(t)){state='off';short='Off';}
  el.textContent=short;
  el.dataset.state=state;
  el.title=String(text||'');
}
function ritualFingerExtended(lm,tip,pip){return lm[tip].y < lm[pip].y-.018;}
// Rotation-tolerant closed-fist recognition: the four long fingers fold back
// toward the palm. The thumb may rest across the fingers or beside the fist.
function ritualHandFistClosed(lm){
 const dist=(i,j)=>Math.hypot(lm[i].x-lm[j].x,lm[i].y-lm[j].y);
 const palmWidth=dist(5,17);
 if(palmWidth<.025)return false;
 // A closed fist folds the four long fingers back toward their MCP knuckles.
 // Euclidean landmark distances make the test less dependent on hand rotation
 // than comparing image-space Y coordinates alone.
 const fingers=[[5,6,8],[9,10,12],[13,14,16],[17,18,20]];
 let curledCount=0,tipToPalmTotal=0;
 const palmCenter={
  x:(lm[0].x+lm[5].x+lm[9].x+lm[13].x+lm[17].x)/5,
  y:(lm[0].y+lm[5].y+lm[9].y+lm[13].y+lm[17].y)/5
 };
 for(const [base,pip,tip] of fingers){
  const baseToPip=dist(base,pip);
  const baseToTip=dist(base,tip);
  const folded=baseToTip<baseToPip*1.72;
  if(folded)curledCount++;
  tipToPalmTotal+=Math.hypot(lm[tip].x-palmCenter.x,lm[tip].y-palmCenter.y);
 }
 const averageTipToPalm=tipToPalmTotal/4;
 // Accept a natural fist when at least three fingers are curled and the
 // fingertips cluster close to the palm. The thumb may rest across or beside it.
 return curledCount>=3 && averageTipToPalm<palmWidth*1.55;
}
function ritualHandFilterPoint(rawX,rawY,state,now,mode='hover'){
 // One-Euro filtering: suppress tiny landmark jitter at rest, but raise the
 // filter cutoff automatically when the hand moves quickly so the pointer stays responsive.
 if(!state||!Number.isFinite(state.x)||!Number.isFinite(state.y))
  return {x:rawX,y:rawY,rawX,rawY,vx:0,vy:0,t:now};
 const rect=canvas?.getBoundingClientRect?.();
 const dt=THREE.MathUtils.clamp((now-(state.t||now))/1000,.014,.18);
 let dx=rawX-(Number.isFinite(state.rawX)?state.rawX:state.x);
 let dy=rawY-(Number.isFinite(state.rawY)?state.rawY:state.y);
 // Reject implausible one-frame landmark jumps without limiting normal fast sweeps.
 const maxStep=Math.max(120,Math.min(rect?.width||640,rect?.height||480)*.40);
 const jump=Math.hypot(dx,dy);
 if(jump>maxStep){const scale=maxStep/jump;dx*=scale;dy*=scale;rawX=state.rawX+dx;rawY=state.rawY+dy;}
 const alpha=(cutoff)=>{const tau=1/(2*Math.PI*cutoff);return 1/(1+tau/dt);};
 const rawVx=dx/dt,rawVy=dy/dt,dAlpha=alpha(1.0);
 state.vx=(state.vx||0)+dAlpha*(rawVx-(state.vx||0));
 state.vy=(state.vy||0)+dAlpha*(rawVy-(state.vy||0));
 const minCutoff=mode==='fist'?2.1:2.45;
 const beta=mode==='fist'?.025:.035;
 const ax=alpha(minCutoff+beta*Math.abs(state.vx));
 const ay=alpha(minCutoff+beta*Math.abs(state.vy));
 let nextX=state.x+(rawX-state.x)*ax;
 let nextY=state.y+(rawY-state.y)*ay;
 // A small dead band removes sub-pixel trembling when the hand is held still.
 if(Math.abs(nextX-state.x)<.35)nextX=state.x;
 if(Math.abs(nextY-state.y)<.35)nextY=state.y;
 state.x=nextX;state.y=nextY;state.rawX=rawX;state.rawY=rawY;state.t=now;
 return state;
}
// Visual and object dragging motion run at the Three.js rendering rate, rather
// than only when MediaPipe returns a hand-landmark result. The exact same
// interpolated position is used for the cursor, grabbing and object dragging.
function ritualUpdateHandPresentation(now=performance.now()){
 if(currentLevel!==2||!ritualHandEnabled||!ritualHandSmoothedPoint||ritualHandLostFrames>=5)return null;
 const target=ritualHandSmoothedPoint;
 if(!ritualHandVisualPoint||!Number.isFinite(ritualHandVisualPoint.x)||!Number.isFinite(ritualHandVisualPoint.y)){
  ritualHandVisualPoint={x:target.x,y:target.y};
  ritualHandVisualAt=now;
 }else{
  const dt=THREE.MathUtils.clamp((now-ritualHandVisualAt)/1000,.001,.05);
  const gap=Math.hypot(target.x-ritualHandVisualPoint.x,target.y-ritualHandVisualPoint.y);
  // More damping at rest, faster convergence for purposeful movements. Never
  // extrapolate past the landmark target, which could cause a pickup bounce.
  const rate=gap<5?20:gap<35?29:gap<95?39:50;
  const k=1-Math.exp(-rate*dt);
  ritualHandVisualPoint.x+=(target.x-ritualHandVisualPoint.x)*k;
  ritualHandVisualPoint.y+=(target.y-ritualHandVisualPoint.y)*k;
  ritualHandVisualAt=now;
 }
 const {x,y}=ritualHandVisualPoint;
 ritualHandLastPoint={x,y};
 ritualPointerMoveAt(x,y);
 return ritualHandVisualPoint;
}
function ritualFistScreenPoint(lm,now){
 if(!canvas)return null;
 // Track the palm centre rather than a fingertip; retain the filter through
 // brief gesture-classification flickers so the cursor never snaps back and forth.
 const rect=canvas.getBoundingClientRect();
 if(!rect.width||!rect.height)return null;
 const x=(lm[0].x+lm[5].x+2*lm[9].x+lm[13].x+lm[17].x)/6;
 const y=(lm[0].y+lm[5].y+2*lm[9].y+lm[13].y+lm[17].y)/6;
 const tx=rect.left+(1-THREE.MathUtils.clamp(x,0,1))*rect.width;
 const ty=rect.top+THREE.MathUtils.clamp(y,0,1)*rect.height;
 ritualFistSmoothPoint=ritualHandFilterPoint(tx,ty,ritualFistSmoothPoint,now,'fist');
 return ritualFistSmoothPoint;
}
function handleRitualHandResults(results){
 if(!ritualHandEnabled||ritualInputMode!=='gesture'||currentLevel!==2)return;
 const ctx=ritualHandCtx,landmarks=results.multiHandLandmarks&&results.multiHandLandmarks[0];
 if(!landmarks){
  
  ritualHandLostFrames++;
  if(ritualHandLostFrames>=5&&ctx)ctx.clearRect(0,0,640,480);
  if(ritualHandLostFrames>=5)$('ritualHandCursor').style.display='none';
  // Ignore brief tracking gaps so a held item is not released halfway through a drag.
  if(ritualHandLostFrames>=10){
   if(ritualHandPinching&&ritualHandLastPoint)ritualPointerUpAt(ritualHandLastPoint.x,ritualHandLastPoint.y);
   ritualHandPinching=false;ritualHandPinchOnFrames=0;ritualHandPinchOffFrames=0;ritualHandVStartAt=0;ritualHandVTriggered=false;
   ritualFistFrames=0;ritualFistReleaseFrames=0;ritualFistTriggered=false;ritualFistSmoothPoint=null;ritualHandSmoothedPoint=null;ritualHandGripBasis=null;ritualHandVisualPoint=null;ritualHandVisualAt=0;
   $('ritualHandCursor')?.classList.remove('fist');
  }
  if(ritualHandLostFrames===1||ritualHandLostFrames%5===0)setRitualHandStatus('Hand not detected. Keep one hand visible to continue.');
  return;
 }
 ritualHandLostFrames=0;
 // Draw the skeleton as a single transparent overlay; the video itself remains untouched.
 if(ctx){
  ctx.clearRect(0,0,640,480);ctx.strokeStyle='rgba(229,202,146,.78)';ctx.fillStyle='rgba(255,239,205,.92)';ctx.lineWidth=2.6;
  const joins=[[0,1,2,3,4],[0,5,6,7,8],[5,9,10,11,12],[9,13,14,15,16],[13,17,18,19,20],[0,17]];
  for(const chain of joins){ctx.beginPath();chain.forEach((id,i)=>{const p=landmarks[id];if(i===0)ctx.moveTo(p.x*640,p.y*480);else ctx.lineTo(p.x*640,p.y*480)});ctx.stroke();}
  for(const p of landmarks){ctx.beginPath();ctx.arc(p.x*640,p.y*480,2.7,0,Math.PI*2);ctx.fill();}
 }
 const tip=landmarks[8],thumb=landmarks[4],rect=canvas.getBoundingClientRect();
 const now=performance.now();
 const pinchDist=Math.hypot(tip.x-thumb.x,tip.y-thumb.y);
 // Calibrate the interaction point in palm-local coordinates while the fingers
 // are open. Freeze that offset as the pinch closes, so fingertip folding cannot
 // pull the cursor away from the target at the exact moment of pickup.
 const pinchMidX=(tip.x+thumb.x)*.5,pinchMidY=(tip.y+thumb.y)*.5;
 const palmX=(landmarks[0].x+landmarks[5].x+2*landmarks[9].x+landmarks[13].x+landmarks[17].x)/6;
 const palmY=(landmarks[0].y+landmarks[5].y+2*landmarks[9].y+landmarks[13].y+landmarks[17].y)/6;
 const widthX=(landmarks[17].x-landmarks[5].x)*rect.width;
 const widthY=(landmarks[17].y-landmarks[5].y)*rect.height;
 const forwardX=(landmarks[9].x-landmarks[0].x)*rect.width;
 const forwardY=(landmarks[9].y-landmarks[0].y)*rect.height;
 const deltaX=(pinchMidX-palmX)*rect.width,deltaY=(pinchMidY-palmY)*rect.height;
 const ww=widthX*widthX+widthY*widthY,ff=forwardX*forwardX+forwardY*forwardY,wf=widthX*forwardX+widthY*forwardY;
 const wd=widthX*deltaX+widthY*deltaY,fd=forwardX*deltaX+forwardY*deltaY;
 const determinant=ww*ff-wf*wf;
 if(determinant>1e-5){
  const measuredA=THREE.MathUtils.clamp((wd*ff-fd*wf)/determinant,-1.5,1.5);
  const measuredB=THREE.MathUtils.clamp((fd*ww-wd*wf)/determinant,-1.5,1.5);
  // Calibrate once from the first visible hand pose. Never chase the changing
  // thumb/index midpoint afterwards: doing so makes the cursor drift as the user
  // closes the fingers, then appear to spring away at pickup.
  if(!ritualHandGripBasis)ritualHandGripBasis={a:measuredA,b:measuredB};
 }
 if(!ritualHandGripBasis)ritualHandGripBasis={a:0,b:0};
 const anchorX=THREE.MathUtils.clamp(palmX+(widthX*ritualHandGripBasis.a+forwardX*ritualHandGripBasis.b)/Math.max(1,rect.width),0,1);
 const anchorY=THREE.MathUtils.clamp(palmY+(widthY*ritualHandGripBasis.a+forwardY*ritualHandGripBasis.b)/Math.max(1,rect.height),0,1);
 const nx=THREE.MathUtils.clamp(1-anchorX,0,1),ny=anchorY;
 const rawX=rect.left+nx*rect.width,rawY=rect.top+ny*rect.height;
 // Keep one filter profile before, during and after the pinch; changing filter
 // modes at pickup used to create a small but visible cursor kick.
 ritualHandSmoothedPoint=ritualHandFilterPoint(rawX,rawY,ritualHandSmoothedPoint,now,'hover');
 const displayPoint=ritualUpdateHandPresentation(now)||ritualHandSmoothedPoint;
 const pinchX=displayPoint.x,pinchY=displayPoint.y;
 const fistClosed=ritualHandFistClosed(landmarks);
 const lidStage=ritualStep===0||ritualStep===3;
 // On lid stages, keep the pointer anchored to the hand centre even if the
 // fist classifier briefly flickers. Switching between hand centre and
 // index fingertip was the main source of visible cursor jumps.
 const fistPointerMode=lidStage&&!ritualHandPinching&&!ritualDrag;
 // Only a clearly closed fist can trigger the lid; herbs and charcoal continue
 // to use the existing pinch controller on their own steps.
 const fistControl=fistClosed&&fistPointerMode;
  // The mascot cue is selected by the current task stage, not by live hand detection.
  // Keep one palm-relative cursor anchor across fist and pinch steps so changing
  // the required gesture never switches the cursor to a different landmark.
 const cx=pinchX,cy=pinchY;
 ritualHandLastPoint={x:cx,y:cy};
 $('ritualHandCursor')?.classList.toggle('fist',!!fistPointerMode);
 window.suisuiLevel2SpriteGestureActivity?.(cx,cy,ritualHandPinching||fistControl);
 // Cursor and held objects are animated by ritualUpdateHandPresentation.
 // Do not write a second competing position here.
 const pinchStart=pinchDist<.067,pinchRelease=pinchDist>.112;
 // Do not register another pass until the fist has opened or left the camera view.
 if(fistClosed){ritualFistFrames++;ritualFistReleaseFrames=0;}
 else{ritualFistFrames=0;ritualFistReleaseFrames++;if(ritualFistReleaseFrames>=2)ritualFistTriggered=false;}
 if(ritualHandPinching){
  ritualHandPinchOffFrames=pinchRelease?ritualHandPinchOffFrames+1:0;
  if(ritualHandPinchOffFrames>=2){
   ritualPointerUpAt(cx,cy);
   ritualHandPinching=false;ritualHandPinchOffFrames=0;ritualHandPinchOnFrames=0;ritualHandLastActionAt=now;
   setRitualHandStatus('Grab released · the item is dropped here or enters automatically if close to Suisui Duck.');return;
  }
  // A pinch can start just outside the pickup radius. Keep it armed and retry
  // while the pinch is held, so moving onto the item acquires it immediately.
  if(!ritualDrag&&!ritualBusy){
   const acquired=ritualPointerDownAt(cx,cy,true);
   if(acquired){setRitualHandStatus('GRAB active · move toward Suisui Duck to place the item.');}
   else{setRitualHandStatus('Pinch held · move over an item to pick it up.');}
   return;
  }
  setRitualHandStatus('GRAB active · move toward Suisui Duck to place the item.');return;
 }
 if(fistControl){
  ritualHandPinchOnFrames=0;
  const inside=ritualIsOverLidOrCavity(cx,cy);
  if(ritualFistFrames>=2&&inside&&!ritualFistTriggered&&!ritualBusy&&now-ritualHandLastActionAt>360){
   ritualFistTriggered=true;ritualHandLastActionAt=now;
   if(ritualStep===0){openRitualLid();setRitualHandStatus('FIST active · opening the lid.');}
   else if(ritualStep===3){closeRitualLid();setRitualHandStatus('FIST active · closing the lid.');}
   return;
  }
  if(!inside){
   // Passing away from the duck re-arms the gesture for another crossing.
   ritualFistTriggered=false;
   setRitualHandStatus('FIST ready · move your fist over Suisui Duck.');
  }else{
   setRitualHandStatus('FIST detected · hold over Suisui Duck to move the lid.');
  }
  return;
 }
 if(!lidStage&&!ritualBusy){
  ritualHandPinchOnFrames=pinchStart?ritualHandPinchOnFrames+1:0;
  if(ritualHandPinchOnFrames>=3){
   ritualHandPinching=true;ritualHandPinchOnFrames=0;ritualHandPinchOffFrames=0;
   ritualFistFrames=0;ritualHandLastActionAt=now;
   const acquired=ritualPointerDownAt(cx,cy,true);
   setRitualHandStatus(acquired?'GRAB active · move your hand to carry the item.':'Pinch held · move over an item to pick it up.');return;
  }
 }
 if(lidStage){setRitualHandStatus('Lid ready · make a fist and move it over Suisui Duck.');}
 else if(pinchDist<.10)setRitualHandStatus('Almost grabbing · bring thumb and index finger together.');
 else setRitualHandStatus('GRAB ready · pinch thumb and index finger to pick up an item.');
}

function resetGame(showToast=true){
 const cleanCameraRestore=duckCleaningCameraHome?{position:duckCleaningCameraHome.position.clone(),quaternion:duckCleaningCameraHome.quaternion.clone(),fov:duckCleaningCameraHome.fov}:null;
 clearDuckCleaningState();if(measuringScaleGroup)measuringScaleGroup.visible=true;if(cleanCameraRestore&&camera){camera.position.copy(cleanCameraRestore.position);camera.quaternion.copy(cleanCameraRestore.quaternion);camera.fov=cleanCameraRestore.fov;camera.updateProjectionMatrix();}
 activePhysicsShards.clear();dirtyTerrainColumns.clear();shardFloorRevision=terrainRevision;
 for(const b of debris){scene.remove(b.mesh);b.mesh.visible=false}debris.length=0;
 for(const p of dust){scene.remove(p.mesh);p.mesh.material.dispose()}dust.length=0;
 for(const p of patches){scene.remove(p.disk);p.disk.material.dispose()}patches.length=0;lastPatchPoint=null;lastPatchAt=0;
 for(const col of soilColumns){col.depth=0;col.lastDugAt=0;col.surfaceSoilRevealed=false;writeTerrainColumn(col,false);for(const c of col.layers){c.removed=false;c.active=col.interactive&&c.layer===0&&!col.surfaceShardPlanned;writeSoilInstance(c,c.layer===0&&!col.surfaceShardPlanned&&!col.siteOverlay,false)}}
 terrainRevision++;shardFloorRevision=terrainRevision;
 if(terrainTiles){terrainTiles.instanceMatrix.needsUpdate=true;if(terrainTiles.instanceColor)terrainTiles.instanceColor.needsUpdate=true;}terrainDirty=false;for(const b of soilInstances)b.instanceMatrix.needsUpdate=true;dirtySoilBatches.clear();
 for(const s of shards){s.covered=!s.surface;s.moved=false;s.physicsActive=false;s.collected=false;s.collecting=false;s.collectionStart=0;s.mesh.visible=s.surface;s.mesh.position.set(s.homeX,s.homeY,s.homeZ);s.mesh.rotation.set(s.homeRX||0,s.homeRot||0,s.homeRZ||0);if(s.homeScale)s.mesh.scale.copy(s.homeScale);s.velocity.set(0,0,0);s.angular.set(0,0,0);s.floorY=s.homeY;syncShardInstance(s)}
 chooseDuckBurialLocation(true);resetPorcelainArtifacts();duckFound=false;duckWelcomePending=false;duckAtPedestal=false;duck.visible=false;if(discoveryMarker)discoveryMarker.visible=false;$('discoveryCallout').classList.remove('show');duck.position.set(DUCK_X,PIT_BOTTOM_Y+.03,DUCK_Z);duck.rotation.set(0,0,0);duck.userData.riseStart=0;duck.userData.riseFromY=PIT_BOTTOM_Y+.03;duck.userData.transferStart=0;duck.userData.transferFrom=null;duck.userData.transferTo=null;nearDuckRemoved=0;removedCount=0;nudgedCount=0;collectedCount=0;normalShardHintShown=false;dragging=false;lastPoint=null;lastCameraPoint=null;closeDuckViewer();updateLevel1CompletionUI();
 $('discoveryModal').classList.remove('show');$('artifactNextDock')?.classList.remove('show');$('actionStatus').classList.remove('active');status('Drag to dig');if($('level1DuckGuideText'))$('level1DuckGuideText').textContent='I’m Suisui Duck! Dig through the soil with Shovel ID1 or your mouse. Move the earth aside, uncover the treasures, and find me!';$('guideText').textContent='Dig through each soil layer. Move broken sherds aside and sweep complete vessels to the display. Suisui Duck is buried separately.';flushRenderBatches();updateProgress(true);if(showToast)toast('Site reset. New burial locations generated.')
}
function resizeDuckViewer(){
 if(!viewerRenderer||!viewerCamera)return;const wrap=$('duckViewerCanvasWrap'),w=Math.max(1,wrap.clientWidth),h=Math.max(1,wrap.clientHeight);viewerRenderer.setSize(w,h,false);viewerCamera.aspect=w/h;viewerCamera.updateProjectionMatrix();
}
function setDuckViewerCamera(){
 if(!viewerCamera)return;const cp=Math.cos(viewerPitch);viewerDistance=THREE.MathUtils.clamp(viewerDistance,viewerMinDistance,viewerMaxDistance);viewerCamera.position.set(viewerDistance*Math.sin(viewerYaw)*cp,viewerDistance*Math.sin(viewerPitch),viewerDistance*Math.cos(viewerYaw)*cp);viewerCamera.lookAt(0,0,0);viewerCamera.updateProjectionMatrix();
}
function fitViewerModel(model){
 optimizeSceneMaterials(model);model.updateMatrixWorld(true);let bounds=new THREE.Box3().setFromObject(model),center=bounds.getCenter(new THREE.Vector3());
 model.position.sub(center);model.updateMatrixWorld(true);bounds=new THREE.Box3().setFromObject(model);
 const sphere=bounds.getBoundingSphere(new THREE.Sphere());
 const fov=(viewerCamera?.fov||37)*Math.PI/180;
 viewerFitDistance=Math.max(1.05,(sphere.radius||.5)/Math.sin(fov*.5)*1.14);
 viewerMinDistance=Math.max(.65,viewerFitDistance*.55);viewerMaxDistance=Math.max(4.5,viewerFitDistance*2.65);
 viewerDistance=viewerFitDistance;return model;
}
function applySmoothCeramicViewerFinish(root){
 if(!root)return;
 root.traverse(o=>{
  if(!o.isMesh)return;
  const originals=Array.isArray(o.material)?o.material:[o.material];
  const finished=originals.map(original=>{
   const source=original||{};
   const ceramic=new THREE.MeshPhysicalMaterial({
    color:source.color?.clone?.()||new THREE.Color('#eee2cc'),
    map:source.map||null,
    alphaMap:source.alphaMap||null,
    transparent:!!source.transparent,
    opacity:Number.isFinite(source.opacity)?source.opacity:1,
    alphaTest:Number.isFinite(source.alphaTest)?source.alphaTest:0,
    vertexColors:!!source.vertexColors,
    roughness:.16,
    metalness:0,
    clearcoat:.92,
    clearcoatRoughness:.09,
    side:THREE.DoubleSide
   });
   ceramic.name='Suisui Duck · Smooth glazed ceramic';
   return ceramic;
  });
  o.material=Array.isArray(o.material)?finished:finished[0];
  o.castShadow=false;o.receiveShadow=false;
 });
}
function makeDuckViewerModel(){
 let model;if(duckTemplate){model=duckTemplate.clone(true);model.scale.multiplyScalar(1.45)}else{model=createDuckGroup();const bounds=new THREE.Box3().setFromObject(model),center=bounds.getCenter(new THREE.Vector3());model.position.sub(center);model.scale.setScalar(.98)}
 model.position.set(0,0,0);model.rotation.set(0,0,0);model.traverse(o=>{if(o.isMesh){o.castShadow=false;o.receiveShadow=false;if(o.material){const mats=Array.isArray(o.material)?o.material:[o.material];mats.forEach(m=>{if(m)m.side=THREE.DoubleSide})}}});return model;
}
function makePorcelainViewerModel(artifact){
 const model=artifact.mesh.clone(true);model.name='Viewer_'+artifact.id;model.position.set(0,0,0);model.rotation.set(0,0,0);model.scale.set(1,artifact.scaleY||1,1);
 model.traverse(o=>{if(o.isMesh){o.castShadow=false;o.receiveShadow=false;if(o.material){const mats=Array.isArray(o.material)?o.material:[o.material];mats.forEach(m=>{if(m)m.side=THREE.DoubleSide})}}});
 return fitViewerModel(model);
}
function ensureDuckViewer(){
 if(viewerRenderer&&viewerScene)return;
 const viewCanvas=$('duckViewerCanvas');viewerScene=new THREE.Scene();viewerScene.background=new THREE.Color('#211a13');viewerScene.fog=new THREE.Fog('#211a13',8,18);
 viewerCamera=new THREE.PerspectiveCamera(37,1,.1,50);viewerDistance=3.1;
 const hemi=new THREE.HemisphereLight(0xe7d7ba,0x25170e,1.5);hemi.name='ViewerHemisphereLight';viewerScene.add(hemi);
 const key=new THREE.DirectionalLight(0xffe2ad,2.0);key.name='ViewerKeyLight';key.position.set(-3,5,4);viewerScene.add(key);
 const fill=new THREE.DirectionalLight(0x9eb9c5,.75);fill.name='ViewerFillLight';fill.position.set(4,1,-4);viewerScene.add(fill);
 const rim=new THREE.DirectionalLight(0xd3a265,1.0);rim.name='ViewerRimLight';rim.position.set(0,3,-4);viewerScene.add(rim);
 viewerRenderer=new THREE.WebGLRenderer({canvas:viewCanvas,antialias:true,alpha:true,powerPreference:'high-performance'});viewerRenderer.setClearColor(0x000000,0);viewerRenderer.setPixelRatio(Math.min(window.devicePixelRatio||1,renderQualityProfile?.maxDpr||1.75));viewerRenderer.outputEncoding=THREE.sRGBEncoding;viewerRenderer.toneMapping=THREE.ACESFilmicToneMapping;viewerRenderer.toneMappingExposure=.98;const viewerEnvironment=createSoftStudioEnvironment(viewerRenderer);if(viewerEnvironment)viewerScene.environment=viewerEnvironment;
 viewCanvas.addEventListener('pointerdown',e=>{viewerDragging=true;viewerLastX=e.clientX;viewerLastY=e.clientY;viewCanvas.setPointerCapture?.(e.pointerId);e.preventDefault()});
 viewCanvas.addEventListener('pointermove',e=>{if(!viewerDragging)return;const dx=e.clientX-viewerLastX,dy=e.clientY-viewerLastY;viewerLastX=e.clientX;viewerLastY=e.clientY;viewerYaw-=dx*.009;viewerPitch=THREE.MathUtils.clamp(viewerPitch+dy*.007,-1.45,1.45);setDuckViewerCamera()});
 const stopDrag=()=>{viewerDragging=false};viewCanvas.addEventListener('pointerup',stopDrag);viewCanvas.addEventListener('pointercancel',stopDrag);viewCanvas.addEventListener('lostpointercapture',stopDrag);
 viewCanvas.addEventListener('wheel',e=>{e.preventDefault();viewerDistance=THREE.MathUtils.clamp(viewerDistance+Math.sign(e.deltaY)*viewerFitDistance*.075,viewerMinDistance,viewerMaxDistance);setDuckViewerCamera()},{passive:false});
 $('duckViewerClose').addEventListener('click',closeDuckViewer);$('duckViewer').addEventListener('pointerdown',e=>{if(e.target===$('duckViewer'))closeDuckViewer()});
 $('duckViewerReset').addEventListener('click',()=>{viewerYaw=.52;viewerPitch=.12;viewerDistance=viewerFitDistance;setDuckViewerCamera()});
 $('duckViewerTurnLeft').addEventListener('click',()=>{viewerYaw-=Math.PI/6;setDuckViewerCamera()});$('duckViewerTurnRight').addEventListener('click',()=>{viewerYaw+=Math.PI/6;setDuckViewerCamera()});
 $('duckViewerZoomIn').addEventListener('click',()=>{viewerDistance=Math.max(viewerMinDistance,viewerDistance-viewerFitDistance*.12);setDuckViewerCamera()});$('duckViewerZoomOut').addEventListener('click',()=>{viewerDistance=Math.min(viewerMaxDistance,viewerDistance+viewerFitDistance*.12);setDuckViewerCamera()});
 window.addEventListener('resize',resizeDuckViewer);
}
function setDuckViewerLighting(dimDuck){
 if(!viewerScene||!viewerRenderer)return;
 const levels=dimDuck?{
  ViewerHemisphereLight:1.12,
  ViewerKeyLight:1.42,
  ViewerFillLight:.50,
  ViewerRimLight:.66
 }:{
  ViewerHemisphereLight:1.5,
  ViewerKeyLight:2.0,
  ViewerFillLight:.75,
  ViewerRimLight:1.0
 };
 viewerScene.traverse(o=>{if(o.isLight&&Object.prototype.hasOwnProperty.call(levels,o.name))o.intensity=levels[o.name]});
 viewerRenderer.toneMappingExposure=dimDuck?.90:.98;
}
const LEVEL1_VIEWER_INTROS={
 duck:{era:'MING DYNASTY · CHENGHUA · 1465–1487',name:'Suisui Duck · Duck-Shaped Incense Burner',description:'Inspired by a Ming Chenghua sancai incense burner unearthed at Jingdezhen. Its duck-shaped lid and colourful glazed details combine playful form with a practical way to release incense smoke.',category:'Sancai-glazed porcelain · Incense burner'},
 chenghuaTripod:{era:'MING DYNASTY · YONGLE · 1403–1424',name:'Blue-and-White Tripod Censer',description:'A three-legged censer with two curved handles, recalling an ancient bronze ding. Cobalt-blue waves and cliff patterns decorate its porcelain body.',category:'Blue-and-white porcelain · Ritual censer'},
 zhengdeBowl:{era:'MING DYNASTY · ZHENGDE · 1506–1521',name:'Scrolling Floral Wide-Mouthed Bowl',description:'This wide-mouthed bowl has a flaring rim and scrolling bao-xiang flower decoration painted in underglaze cobalt blue, a hallmark of Ming blue-and-white ware.',category:'Blue-and-white porcelain · Bowl'},
 xuandePeacockCup:{era:'MING DYNASTY · XUANDE · 1426–1435',name:'Peacock-Green-Glazed Stem Cup',description:'A raised-foot cup finished in vivid peacock-green glaze. Its broad drinking bowl and narrow stem give the vessel a distinctive silhouette.',category:'Peacock-green glazed porcelain · Stem cup'},
 chenghuaGreenBox:{era:'MING DYNASTY · CHENGHUA · 1465–1487',name:'Green-Painted Covered Box',description:'A small lidded box with a white-glazed surface, decorated with green scrolling plants and lingzhi motifs. The separate cover protects its contents.',category:'White-glazed porcelain · Covered box'},
 yongleWaterdrop:{era:'MING DYNASTY · YONGLE · 1403–1424',name:'White-Glazed Water Dropper',description:'A compact white-glazed vessel traditionally used on a scholar’s desk. It adds small, controlled drops of water when grinding and preparing ink.',category:'White-glazed porcelain · Scholar’s utensil'}
};
function updateLevel1ViewerInfo(key){
 const info=LEVEL1_VIEWER_INTROS[key]||LEVEL1_VIEWER_INTROS.duck;
 const fields=[['duckViewerEra',info.era],['duckViewerObjectName',info.name],['duckViewerDescription',info.description],['duckViewerCategory',info.category]];
 for(const [id,value] of fields){const el=$(id);if(el)el.textContent=value;}
}
// Six Level-1 exhibits: five collectible porcelain vessels plus restored Suisui Duck.
function isLevel1CollectionComplete(){
 return currentLevel===1 && duckAtPedestal &&
  porcelainArtifacts.length===PORCELAIN_ARTIFACT_COUNT &&
  porcelainArtifacts.every(item=>item.collected===true);
}
function updateLevel1CompletionUI(){
 const ready=isLevel1CollectionComplete();
 const button=$('duckViewerNextLevel');
 if(button){button.hidden=!ready;button.setAttribute('aria-hidden',String(!ready));}
 const hint=$('duckViewerCollectStatus');
 if(hint){
  const recovered=porcelainArtifacts.filter(item=>item.collected).length;
  if(ready)hint.textContent='All 6 exhibits recovered · Level 01 ready to complete!';
  else if(!duckAtPedestal)hint.textContent=`Porcelain treasures ${recovered}/${PORCELAIN_ARTIFACT_COUNT} · Restore Suisui Duck to finish`;
  else hint.textContent=`Porcelain treasures ${recovered}/${PORCELAIN_ARTIFACT_COUNT} · Collect all five to unlock completion`;
  hint.classList.toggle('ready',ready);
 }
 return ready;
}
function openDuckViewer(){
 if(!duckAtPedestal){toast('Find Suisui Duck and place it on the display first.');return}if(!THREE||!scene){toast('3D scene loading…');return}
 ensureDuckViewer();setDuckViewerLighting(true);viewerScene.background=null;viewerScene.fog=null;viewerRenderer.setClearColor(0x000000,0);viewerActiveArtifact=null;if(viewerModel){viewerScene.remove(viewerModel);viewerModel=null}
 viewerModel=makeDuckViewerModel();fitViewerModel(viewerModel);applySmoothCeramicViewerFinish(viewerModel);viewerScene.add(viewerModel);viewerYaw=0;viewerPitch=.045;viewerDistance=viewerFitDistance;
 $('duckViewerTitle').textContent='Suisui Duck · 360° View';
 updateLevel1ViewerInfo('duck');
 $('duckViewer').classList.add('duck-model-view');
 updateLevel1CompletionUI();$('duckViewer').classList.add('show');$('duckViewer').setAttribute('aria-hidden','false');resizeDuckViewer();setDuckViewerCamera();
}
function openPorcelainViewer(artifact){
 if(!artifact||!artifact.collected||!THREE||!scene)return;
 // The five excavated porcelain artifacts share Suisui Duck's 360° display.
 // Keep each artifact's own GLB texture/material, but unify the viewport theme.
 ensureDuckViewer();setDuckViewerLighting(true);
 viewerScene.background=null;viewerScene.fog=null;
 viewerRenderer.setClearColor(0x000000,0);
 viewerActiveArtifact=artifact;
 if(viewerModel){viewerScene.remove(viewerModel);viewerModel=null}
 viewerModel=makePorcelainViewerModel(artifact);
 viewerScene.add(viewerModel);
 viewerYaw=0;viewerPitch=.045;viewerDistance=viewerFitDistance;
 $('duckViewerTitle').textContent=artifact.title+' · 360° View';
 updateLevel1ViewerInfo(artifact.id);
 const modal=$('duckViewer');
 modal.classList.add('duck-model-view');
 updateLevel1CompletionUI();
 modal.classList.add('show');modal.setAttribute('aria-hidden','false');
 resizeDuckViewer();setDuckViewerCamera();
}
function closeDuckViewer(){$('duckViewer')?.classList.remove('show','duck-model-view');$('duckViewer')?.setAttribute('aria-hidden','true');viewerDragging=false;viewerActiveArtifact=null}
function registerDictionary(){if(!window.AR||!AR.DICTIONARIES)return false;AR.DICTIONARIES.SUISUI={nBits:25,tau:2,codeList:['0x1084210UL','0x183a01UL']};return true}
// Lower-resolution processing substantially reduces CPU time spent decoding the AR marker.
let CAMERA_DETECT_INTERVAL=33;const TRACK_W=480,TRACK_H=360;
const trackCanvas=document.createElement('canvas');trackCanvas.width=TRACK_W;trackCanvas.height=TRACK_H;const trackCtx=trackCanvas.getContext('2d',{willReadFrequently:true}),camCtx=$('cameraOverlay').getContext('2d');
function setLevel1MarkerPresentation(){
 const isBrush=duckCleaningMode,code=isBrush?BRUSH_MARKER_SVG:MARKER_SVG,idLabel=isBrush?'ID2':'ID1';
 const title=$('cameraModuleTitle');if(title){const label=title.querySelector('span');if(label)label.textContent=(isBrush?'Brush Tracking · ':'Shovel Tracking · ')+idLabel;else title.textContent=(isBrush?'Brush Tracking · ':'Shovel Tracking · ')+idLabel;}
 if($('markerPreview'))$('markerPreview').innerHTML=code;
 const panel=document.querySelector('.artifactPanel');if(panel){const h=panel.querySelector('h3'),b=panel.querySelector('.markerCopy b');if(h)h.textContent=(isBrush?'Brush ':'Shovel ')+idLabel;if(b)b.textContent='Marker '+idLabel;panel.setAttribute('aria-label',(isBrush?'Brush':'Shovel')+' marker '+idLabel);}
}
function cameraStatus(text){$('cameraDot').classList.toggle('live',cameraRunning&&markerFound);$('cameraStatus').textContent=text||(!cameraRunning?'':markerFound?'Marker detected':'');$('markerReadout').textContent=markerFound?(duckCleaningMode?'ID2':'ID1'):'';$('cameraBtn').textContent=cameraRunning?'Stop Camera':'Use Camera';if($('cameraBottomBtn'))$('cameraBottomBtn').textContent=cameraRunning?'Stop Camera':'Start Camera';$('modeText').textContent=cameraRunning?(duckCleaningMode?'CAMERA · BRUSH':'CAMERA · SHOVEL'):(duckCleaningMode?'CLEANING MODE':'LEVEL 01 · EXCAVATION');if($('cleanCameraBtn'))$('cleanCameraBtn').textContent='Clean marked clods'}
// Level 01: explicit one-time input selection, then persistent bottom-left switching.
let level1InputMode=null,level1ModeEpoch=0,level1ModeUIBound=false;
function bindLevel1InputModeUI(){
 if(level1ModeUIBound)return;
 const mouse=$('level1ChooseMouse'),camera=$('level1ChooseCamera');
 if(!mouse||!camera)return;
 level1ModeUIBound=true;
 mouse.addEventListener('click',()=>setLevel1InputMode('mouse'));
 camera.addEventListener('click',()=>setLevel1InputMode('camera'));
}
function resetLevel1InputModePrompt(){
 level1ModeEpoch++;
 if(cameraRunning||cameraStream)stopCamera();
 level1InputMode=null;
 dragging=false;duckCleaningPointerDown=false;lastPoint=null;lastPatchPoint=null;duckCleaningLastBrushPoint=null;
 if(tool)tool.visible=false;if(brushRing)brushRing.visible=false;
 document.body.classList.remove('level1-mode-mouse','level1-mode-camera','level1-mode-chosen');
 const dock=$('level1ControlDock'),menu=$('level1GuideModeMenu'),title=$('cameraModuleTitle'),buttons=$('level1ModeButtons'),download=$('downloadMarkersBtn');
 if(menu&&buttons)menu.appendChild(buttons);
  // Show the real mode choices immediately on each new Level 1 entry.
  window.suisuiLevel1GuideModeMenu?.open();
  if(title&&download&&download.parentElement!==title)title.appendChild(download);
 if(dock)dock.classList.remove('active');
 if(download){download.hidden=true;download.style.display='none';}
 for(const id of ['level1ChooseMouse','level1ChooseCamera']){
  const button=$(id);if(button){button.classList.remove('selected');button.setAttribute('aria-pressed','false');button.disabled=false;}
 }
 const speech=$('level1DuckGuideText');
 if(speech)speech.textContent='Hi! I’m Suisui Duck. Choose Mouse or Camera Tracking below, then let’s find some treasures!';
 window.suisuiGuideMotion?.reset();
 if($('modeText'))$('modeText').textContent='CHOOSE HOW TO PLAY';
 if($('actionStatus')){$('actionStatus').textContent='Select Mouse or Camera Tracking';}
}
function hideLevel1InputUI(){
 level1ModeEpoch++;
 level1InputMode=null;
 if(cameraRunning||cameraStream)stopCamera();
 const download=$('downloadMarkersBtn');if(download){download.hidden=true;download.style.display='none';}
 const dock=$('level1ControlDock');if(dock)dock.classList.remove('active');
 window.suisuiLevel1GuideModeMenu?.close();
 document.body.classList.remove('level1-mode-mouse','level1-mode-camera','level1-mode-chosen');
}
async function setLevel1InputMode(nextMode){
 if(currentLevel!==1||!['mouse','camera'].includes(nextMode))return;
 const epoch=++level1ModeEpoch;
 const previous=level1InputMode;
 level1InputMode=nextMode;
 dragging=false;duckCleaningPointerDown=false;lastPoint=null;lastPatchPoint=null;
 duckCleaningLastBrushPoint=null;cameraScreenTarget=null;cameraScreenSmoothed=null;
 const speech=$('level1DuckGuideText'),dock=$('level1ControlDock'),menu=$('level1GuideModeMenu'),buttons=$('level1ModeButtons'),download=$('downloadMarkersBtn'),title=$('cameraModuleTitle');
 if(buttons&&menu)menu.appendChild(buttons);
 if(download&&title&&download.parentElement!==title)title.appendChild(download);
 if(dock)dock.classList.remove('active');
 window.suisuiLevel1GuideModeMenu?.close();
 document.body.classList.toggle('level1-mode-mouse',nextMode==='mouse');
 document.body.classList.toggle('level1-mode-camera',nextMode==='camera');
 document.body.classList.add('level1-mode-chosen');
 window.suisuiGuideMotion?.selectMode(nextMode,duckCleaningMode);
 for(const [id,mode] of [['level1ChooseMouse','mouse'],['level1ChooseCamera','camera']]){
  const button=$(id);if(button){const selected=mode===nextMode;button.classList.toggle('selected',selected);button.setAttribute('aria-pressed',String(selected));}
 }
 if(download){download.hidden=nextMode!=='camera';download.style.display=nextMode==='camera'?'inline-flex':'none';}
 const action=$('actionStatus');
 if(nextMode==='mouse'){
  if(cameraRunning||cameraStream)stopCamera();
  if(tool)tool.visible=false;
  if(brushRing)brushRing.visible=false;
  if(duckCleaningMode){
   if(speech)speech.textContent='Mouse mode! I’m taking out my mouse. Brush my soil clods slowly and gently, please!';
   if(action)action.textContent='Drag across the clods to clean';
  }else{
   if(speech)speech.textContent='Mouse mode! I’m taking out my mouse. Drag to dig and find the five porcelain treasures!';
   if(action)action.textContent='Mouse mode · Drag to dig';
  }
  if($('modeText'))$('modeText').textContent='MOUSE · LEVEL 01';
  if(previous!==nextMode)toast('Mouse control selected');
  return;
 }
 if(speech)speech.textContent=duckCleaningMode
  ?'Camera tracking! Brush ID2 is ready. Brush slowly and gently so you don’t damage me!'
  :'Camera tracking! I’m taking out my shovel. Download the markers, then use Shovel ID1 to dig!';
 if(action)action.textContent='Camera tracking · Allow access and scan a marker';
 if($('modeText'))$('modeText').textContent='CAMERA · LEVEL 01';
 if(cameraRunning)return;
 const started=await startCamera();
 if(epoch!==level1ModeEpoch||level1InputMode!=='camera'||currentLevel!==1){if(started)stopCamera();return;}
 if(!started){
  if(speech)speech.textContent='I couldn’t access the camera. Allow camera permission on HTTPS or localhost, then click me to retry Camera Tracking or switch to Mouse.';
  if(action)action.textContent='Camera unavailable · Retry or switch to Mouse';
 }
}
function toggleMirror(){mirrorCorrection=!mirrorCorrection;$('cameraVideo').classList.toggle('mirror',mirrorCorrection);if($('mirrorBtn'))$('mirrorBtn').textContent=mirrorCorrection?'Mirror: On':'Mirror: Off';if($('mirrorBottomBtn'))$('mirrorBottomBtn').textContent=mirrorCorrection?'Mirror: On':'Mirror: Off';toast(mirrorCorrection?'Mirror on':'Mirror off')}
async function ensureMarkerLibraries(){if(window.AR&&window.CV)return true;await loadFirst(['https://cdn.jsdelivr.net/gh/damianofalcioni/js-aruco2@master/src/cv.js','https://unpkg.com/js-aruco2@latest/src/cv.js']);await loadFirst(['https://cdn.jsdelivr.net/gh/damianofalcioni/js-aruco2@master/src/aruco.js','https://unpkg.com/js-aruco2@latest/src/aruco.js']);return !!(window.AR&&window.CV)}
function initLevel1MarkerWorker(){
 if(level1MarkerWorkerReady)return Promise.resolve(true);
 if(level1MarkerWorkerInitPromise)return level1MarkerWorkerInitPromise;
 if(typeof Worker!=='function'||typeof Blob!=='function'||!URL?.createObjectURL)return Promise.resolve(false);
 const workerSource=`
 self.window=self;
 let detector=null;
 self.onmessage=function(event){
  const message=event.data||{};
  if(message.type==='init'){
   try{
    const bases=message.bases||[];let loaded=false;
    for(let i=0;i<bases.length;i++){
     try{importScripts(bases[i]+'/cv.js',bases[i]+'/aruco.js');if(self.AR&&self.CV){loaded=true;break;}}
     catch(error){/* Try the next CDN mirror. */}
    }
    if(!loaded)throw new Error('Could not load the marker detector inside the tracking worker.');
    self.AR.DICTIONARIES=self.AR.DICTIONARIES||{};
    self.AR.DICTIONARIES.SUISUI={nBits:25,tau:2,codeList:['0x1084210UL','0x183a01UL']};
    detector=new self.AR.Detector({dictionaryName:'SUISUI',maxHammingDistance:4});
    self.postMessage({type:'ready'});
   }catch(error){self.postMessage({type:'initError',message:error&&error.message?error.message:String(error)});}
   return;
  }
  if(message.type==='detect'&&detector){
   try{
    const pixels=new Uint8ClampedArray(message.buffer);
    const frame=typeof ImageData==='function'?new ImageData(pixels,message.width,message.height):{data:pixels,width:message.width,height:message.height};
    const marks=detector.detect(frame).map(function(mark){return{id:mark.id,corners:mark.corners.map(function(point){return{x:point.x,y:point.y};})};});
    self.postMessage({type:'result',marks:marks,now:message.now,width:message.width,height:message.height,session:message.session});
   }catch(error){self.postMessage({type:'detectError',message:error&&error.message?error.message:String(error),session:message.session});}
  }
 };
 `;
 let workerUrl=null,worker=null;
 try{
  workerUrl=URL.createObjectURL(new Blob([workerSource],{type:'text/javascript'}));
  worker=new Worker(workerUrl);level1MarkerWorker=worker;
 }catch(error){if(workerUrl)URL.revokeObjectURL(workerUrl);console.warn('Level 1 marker worker unavailable; using the compatible main-thread detector.',error);return Promise.resolve(false);}
 level1MarkerWorkerInitPromise=new Promise(resolve=>{
  let settled=false;
  const timeout=setTimeout(()=>settle(false),2600);
  function settle(ok){
   if(settled)return;settled=true;clearTimeout(timeout);
   if(workerUrl){URL.revokeObjectURL(workerUrl);workerUrl=null;}
   if(ok){level1MarkerWorkerReady=true;CAMERA_DETECT_INTERVAL=24;}
   else{
    level1MarkerWorkerReady=false;level1MarkerWorkerBusy=false;
    try{worker.terminate();}catch(_){}
    if(level1MarkerWorker===worker)level1MarkerWorker=null;
    level1MarkerWorkerInitPromise=Promise.resolve(false);
   }
   resolve(ok);
  }
  worker.onmessage=event=>{
   const message=event.data||{};
   if(message.type==='ready'){settle(true);return;}
   if(message.type==='initError'){console.warn('Level 1 marker worker initialization failed:',message.message);settle(false);return;}
   if(message.type==='result'){
    level1MarkerWorkerBusy=false;
    if(message.session!==cameraTrackingEpoch||!cameraRunning)return;
    processLevel1MarkerResult(message.marks||[],message.now,message.width,message.height);
    return;
   }
   if(message.type==='detectError'){
    level1MarkerWorkerBusy=false;
    if(message.session===cameraTrackingEpoch&&cameraRunning){
     console.warn('Level 1 marker worker detection error; switching to the compatible detector:',message.message);
     level1MarkerWorkerReady=false;CAMERA_DETECT_INTERVAL=33;
     try{worker.terminate();}catch(_){}
     if(level1MarkerWorker===worker)level1MarkerWorker=null;
    }
   }
  };
  worker.onerror=event=>{
   console.warn('Level 1 marker worker stopped; switching to the compatible detector.',event?.message||event);
   if(!settled)settle(false);
   else{
    level1MarkerWorkerReady=false;level1MarkerWorkerBusy=false;
    try{worker.terminate();}catch(_){}
    if(level1MarkerWorker===worker)level1MarkerWorker=null;
    CAMERA_DETECT_INTERVAL=33;
   }
  };
  try{worker.postMessage({type:'init',bases:['https://cdn.jsdelivr.net/gh/damianofalcioni/js-aruco2@master/src','https://unpkg.com/js-aruco2@latest/src']});}
  catch(error){console.warn('Could not initialize the Level 1 marker worker:',error);settle(false);}
 });
 return level1MarkerWorkerInitPromise;
}
function processLevel1MarkerResult(marks,now,w,h){
 const sx=640/w,sy=480/h;
 const requiredMarkerId=duckCleaningMode?1:0;
 const m=marks.find(x=>x.id===requiredMarkerId),wasMarkerFound=markerFound;
 if(!m){
  const otherMarker=marks.find(x=>x.id!==requiredMarkerId);
  if(otherMarker){
   markerFound=false;cameraScreenTarget=null;cameraScreenSmoothed=null;
   if(duckCleaningMode){duckCleaningLastBrushPoint=null;duckCleaningCameraTargetRoot=null;duckCleaningCameraTargetSince=0;}
   cameraStatus(duckCleaningMode?'Shovel marker ID1 detected. Please use Brush marker ID2.':'Brush marker ID2 detected. Please use Shovel marker ID1.');
   if(now-cameraOverlayLastClearedAt>220){camCtx.clearRect(0,0,640,480);cameraOverlayLastClearedAt=now;}
   return;
  }
  const markerAge=now-cameraLastSeenAt;
  markerFound=markerAge<420;
  if(duckCleaningMode&&markerAge>420){cameraScreenTarget=null;cameraScreenSmoothed=null;duckCleaningLastBrushPoint=null;duckCleaningCameraTargetRoot=null;duckCleaningCameraTargetSince=0;}
  if(wasMarkerFound&&!markerFound)cameraStatus('');
  if(markerAge>360&&now-cameraOverlayLastClearedAt>220){camCtx.clearRect(0,0,640,480);cameraOverlayLastClearedAt=now;}
  return;
 }
 const reacquired=now-cameraLastSeenAt>300;
 if(reacquired){cameraWorldSmoothed=null;cameraScreenSmoothed=null;lastPoint=null;duckCleaningLastBrushPoint=null;}
 markerFound=true;cameraLastSeenAt=now;cameraOverlayLastClearedAt=0;const refreshCameraStatus=!wasMarkerFound||reacquired;
 const cs=m.corners;camCtx.clearRect(0,0,640,480);camCtx.strokeStyle=duckCleaningMode?'#c4e4b3':'#f5d28f';camCtx.lineWidth=4;camCtx.beginPath();camCtx.moveTo(cs[0].x*sx,cs[0].y*sy);for(let i=1;i<cs.length;i++)camCtx.lineTo(cs[i].x*sx,cs[i].y*sy);camCtx.closePath();camCtx.stroke();
 const cx=cs.reduce((a,p)=>a+p.x,0)/4,cy=cs.reduce((a,p)=>a+p.y,0)/4,drawX=cx*sx,drawY=cy*sy;
 camCtx.beginPath();camCtx.arc(drawX,drawY,6,0,Math.PI*2);camCtx.fillStyle='#fff2c8';camCtx.fill();
 const rawX=(cx/w-.5)*W,rawZ=(cy/h-.5)*D;cameraWorldTarget=new THREE.Vector3(rawX,0,rawZ);
 if(duckCleaningMode){const rect=canvas.getBoundingClientRect();cameraScreenTarget={x:rect.left+(cx/w)*rect.width,y:rect.top+(cy/h)*rect.height};if(refreshCameraStatus)cameraStatus('Brush marker ID2 recognized · Sweep across the duck to clean');}
 else if(refreshCameraStatus)cameraStatus('Shovel marker ID1 detected · Smooth tracking');
 lastCameraPoint=cameraWorldTarget.clone();
}
async function startCamera(){
 if(cameraRunning)return true;
 if(!navigator.mediaDevices?.getUserMedia){toast('Use HTTPS or localhost and allow camera access.');return false;}
 try{
  await ensureMarkerLibraries();if(!window.AR||!window.CV)throw new Error('Visual tracking libraries failed to load');
  registerDictionary();detector=new AR.Detector({dictionaryName:'SUISUI',maxHammingDistance:4});
  // Initialize the background detector while the browser is requesting camera access.
  const workerReadyPromise=initLevel1MarkerWorker();
  cameraStream=await navigator.mediaDevices.getUserMedia({video:{width:{ideal:window.suisuiMobile?640:960},height:{ideal:window.suisuiMobile?480:720},frameRate:{ideal:window.suisuiMobile?30:60,max:window.suisuiMobile?30:60},facingMode:{ideal:'user'}},audio:false});
  const v=$('cameraVideo');v.muted=true;v.playsInline=true;v.autoplay=true;v.srcObject=cameraStream;await v.play();v.classList.toggle('mirror',mirrorCorrection);
  $('cameraPlaceholder').style.display='none';$('cameraOverlay').style.display='block';
  await workerReadyPromise;
  cameraTrackingEpoch++;cameraRunning=true;markerFound=false;lastCameraPoint=null;lastPoint=null;lastDetectAt=0;
  cameraWorldTarget=null;cameraWorldSmoothed=null;cameraScreenTarget=null;cameraScreenSmoothed=null;cameraLastSeenAt=0;cameraLastDigAt=0;cameraOverlayLastClearedAt=0;duckCleaningBrushLastHitAt=0;duckCleaningLastBrushPoint=null;duckCleaningLastBrushAt=0;duckCleaningCameraTargetRoot=null;duckCleaningCameraTargetSince=0;if(duckCleaningMode){if(!duckCleaningBrush)createDuckCleaningBrush();if(!duckCleaningBrushTargetPosition)duckCleaningBrushTargetPosition=new THREE.Vector3();if(!duckCleaningBrushTargetQuaternion)duckCleaningBrushTargetQuaternion=new THREE.Quaternion();}
  cameraStatus('');requestAnimationFrame(trackLoop);toast('Camera on');return true;
 }catch(e){console.error(e);stopCamera();toast('Camera error. Check access or close other apps.');return false;}
}
function stopCamera(){
 cameraTrackingEpoch++;cameraRunning=false;markerFound=false;lastCameraPoint=null;cameraWorldTarget=null;cameraWorldSmoothed=null;cameraScreenTarget=null;cameraScreenSmoothed=null;cameraLastSeenAt=0;duckCleaningCameraTargetRoot=null;duckCleaningCameraTargetSince=0;lastPoint=null;
 if(tool)tool.visible=false;if(brushRing)brushRing.visible=false;if(duckCleaningBrush)duckCleaningBrush.visible=false;duckCleaningBrushTargetPosition=null;duckCleaningBrushTargetQuaternion=null;
 if(cameraStream){cameraStream.getTracks().forEach(t=>t.stop());cameraStream=null;}
 $('cameraVideo').srcObject=null;$('cameraOverlay').style.display='none';$('cameraPlaceholder').style.display='block';camCtx.clearRect(0,0,640,480);
 cameraStatus('');$('cameraBtn').textContent='Use Camera';if($('cameraBottomBtn'))$('cameraBottomBtn').textContent='Start Camera';$('modeText').textContent=duckCleaningMode?'CLEANING MODE':'LEVEL 01 · EXCAVATION';toast('Camera off');
}
function trackLoop(now){
 if(!cameraRunning)return;requestAnimationFrame(trackLoop);
 const v=$('cameraVideo');if(now-lastDetectAt<CAMERA_DETECT_INTERVAL||v.readyState<2)return;
 // Never queue stale frames behind a slow worker: process the newest available frame instead.
 if(level1MarkerWorkerReady&&level1MarkerWorkerBusy)return;
 lastDetectAt=now;
 try{
  const w=TRACK_W,h=TRACK_H;
  trackCtx.save();trackCtx.filter='grayscale(1) contrast(1.24) brightness(1.06)';if(mirrorCorrection){trackCtx.translate(w,0);trackCtx.scale(-1,1);}trackCtx.drawImage(v,0,0,w,h);trackCtx.restore();
  const frame=trackCtx.getImageData(0,0,w,h);
  if(level1MarkerWorkerReady&&level1MarkerWorker){
   level1MarkerWorkerBusy=true;
   try{level1MarkerWorker.postMessage({type:'detect',buffer:frame.data.buffer,width:w,height:h,now:now,session:cameraTrackingEpoch},[frame.data.buffer]);}
   catch(error){level1MarkerWorkerBusy=false;console.warn('Worker frame transfer failed; using main-thread detection for this frame.',error);processLevel1MarkerResult(detector.detect(frame),now,w,h);}
   return;
  }
  processLevel1MarkerResult(detector.detect(frame),now,w,h);
 }catch(e){console.warn(e);cameraStatus('Tracking error: improve the lighting and keep the marker flat.');}
}
function buildCombinedMarkerSheetSVG(){
 const inner=svg=>svg.replace(/^<svg[^>]*>/,'').replace(/<\/svg>$/,'');
 const shovel=inner(MARKER_SVG),brush=inner(BRUSH_MARKER_SVG);
 return `<svg xmlns="http://www.w3.org/2000/svg" width="320mm" height="190mm" viewBox="0 0 320 190">
  <rect width="320" height="190" fill="#fff"/>
  <rect x="5" y="5" width="150" height="178" rx="2" fill="#fff" stroke="#d8d1c4" stroke-width=".6"/>
  <rect x="165" y="5" width="150" height="178" rx="2" fill="#fff" stroke="#d8d1c4" stroke-width=".6"/>
  <text x="80" y="21" text-anchor="middle" font-family="Arial,sans-serif" font-size="14" font-weight="700" fill="#29251f">ID1 · SHOVEL</text>
  <text x="240" y="21" text-anchor="middle" font-family="Arial,sans-serif" font-size="14" font-weight="700" fill="#29251f">ID2 · SOFT BRUSH</text>
  <g transform="translate(17 30) scale(8.4)">${shovel}</g>
  <g transform="translate(177 30) scale(8.4)">${brush}</g>
  <text x="80" y="171" text-anchor="middle" font-family="Arial,sans-serif" font-size="9" fill="#514a40">For digging and excavation</text>
  <text x="240" y="171" text-anchor="middle" font-family="Arial,sans-serif" font-size="9" fill="#514a40">For cleaning Suisui Duck</text>
  <text x="160" y="187" text-anchor="middle" font-family="Arial,sans-serif" font-size="7" fill="#6a6258">Print at 100% size · Keep each black marker square clear</text>
 </svg>`;
}
function downloadMarkers(){
 const blob=new Blob([buildCombinedMarkerSheetSVG()],{type:'image/svg+xml;charset=utf-8'}),url=URL.createObjectURL(blob),a=document.createElement('a');
 a.href=url;a.download='suisui-level1-markers-ID1-shovel-ID2-brush.svg';a.click();setTimeout(()=>URL.revokeObjectURL(url),1000);
 toast('Marker sheet downloaded: ID1 is the Shovel; ID2 is the Soft Brush.');
}

function normalisePorcelainModel(root){
 root.updateMatrixWorld(true);
 const box=new THREE.Box3().setFromObject(root),size=box.getSize(new THREE.Vector3());
 const max=Math.max(size.x,size.y,size.z);
 if(!max)throw new Error('The GLB contains no visible porcelain geometry');
 const center=box.getCenter(new THREE.Vector3());
 const wrapper=new THREE.Group(),placement=new THREE.Group();
 // Use an outer placement transform so GLB nodes with baked scene matrices are normalized correctly.
 // Keep the model's bottom on local Y=0 while centring its footprint around X/Z.
 placement.position.set(-center.x,-box.min.y,-center.z);placement.add(root);wrapper.add(placement);wrapper.scale.setScalar(1/max);
 wrapper.traverse(node=>{if(node.isMesh){node.castShadow=true;node.receiveShadow=true;const mats=Array.isArray(node.material)?node.material:[node.material];mats.forEach(material=>{if(material)material.side=THREE.DoubleSide;});}});
 wrapper.userData.sourceSize=size;wrapper.userData.normalizedHeight=size.y/max;
 return wrapper;
}
async function decodeBundledGzipBase64(url,label){
 return await takeModelBytes(url);
}
async function loadBundledPorcelainTemplates(){
 if(!loader)throw new Error('The GLB loader is unavailable; the five porcelain models cannot be loaded.');
 const bundle=BUNDLED_PORCELAIN_GLB_GZIP_BASE64;
 for(let i=0;i<PORCELAIN_TYPES.length;i++){
  const type=PORCELAIN_TYPES[i],encoded=type.bundleKey==='level3YongleCenser'
   ?LEVEL3_OFFERING_GLB_GZIP_BASE64.censer:bundle[type.bundleKey];
  if(!encoded)throw new Error('Missing bundled GLB data for '+type.title);
  $('loadError').innerHTML='Preparing the five museum porcelain models…<br><small>'+type.title+' ('+(i+1)+' / '+PORCELAIN_TYPES.length+')</small>';
  const arrayBuffer=await decodeBundledGzipBase64(encoded,type.title);
  const template=await new Promise((resolve,reject)=>{
   try{loader.parse(arrayBuffer,'',gltf=>{
    try{if(!gltf||!gltf.scene)throw new Error('The GLB has no scene root');resolve(normalisePorcelainModel(gltf.scene));}
    catch(error){reject(error);}
   },reject);}catch(error){reject(error);}
  });
  template.name='Bundled_'+type.id;template.userData.porcelainTitle=type.title;template.userData.porcelainTitle=type.title;
  bundledPorcelainTemplates.set(type.id,template);
  // Yield between substantial GLB parses so the browser can paint the loading message.
  await new Promise(resolve=>requestAnimationFrame(()=>resolve()));
 }
 $('shardModelStatus').textContent='Five supplied porcelain GLB models loaded';
 return true;
}
function normaliseModel(root,frontYawOffset=0){root.updateMatrixWorld(true);const box=new THREE.Box3().setFromObject(root),size=box.getSize(new THREE.Vector3()),center=box.getCenter(new THREE.Vector3()),max=Math.max(size.x,size.y,size.z);if(!max)throw new Error('The model contains no visible mesh');const wrapper=new THREE.Group();root.position.sub(center);root.rotation.y+=frontYawOffset;wrapper.add(root);wrapper.scale.setScalar(1/max);wrapper.traverse(o=>{if(o.isMesh){o.castShadow=true;o.receiveShadow=true;const mats=Array.isArray(o.material)?o.material:[o.material];mats.forEach(m=>m.side=THREE.DoubleSide)}});wrapper.userData.sourceSize=size;wrapper.userData.normalizedHeight=size.y/max;wrapper.userData.frontYawOffset=frontYawOffset;return wrapper}
function applySmoothCeramicDuckFinish(root){
 if(!root)return root;
 root.traverse(o=>{
  if(!o.isMesh||!o.material)return;
  const makeGlazed=source=>{
   if(!source)return source;
   if(source.userData?.suisuiGlazedCeramic)return source;
   let ceramic;
   if(source.isMeshPhysicalMaterial){
    ceramic=source.clone();
    ceramic.roughness=.16;
    ceramic.metalness=0;
    ceramic.clearcoat=.90;
    ceramic.clearcoatRoughness=.085;
    ceramic.bumpMap=null;ceramic.bumpScale=0;
    ceramic.normalMap=null;
    ceramic.roughnessMap=null;
    ceramic.metalnessMap=null;
   }else{
    ceramic=new THREE.MeshPhysicalMaterial({
     name:source.name||'Suisui Duck · Smooth glazed ceramic',
     color:source.color?.clone?.()||new THREE.Color('#eee2cc'),
     map:source.map||null,
     alphaMap:source.alphaMap||null,
     lightMap:source.lightMap||null,
     lightMapIntensity:Number.isFinite(source.lightMapIntensity)?source.lightMapIntensity:1,
     aoMap:source.aoMap||null,
     aoMapIntensity:Number.isFinite(source.aoMapIntensity)?source.aoMapIntensity:1,
     emissive:source.emissive?.clone?.()||new THREE.Color(0x000000),
     emissiveMap:source.emissiveMap||null,
     emissiveIntensity:Number.isFinite(source.emissiveIntensity)?source.emissiveIntensity:1,
     roughness:.16,
     metalness:0,
     clearcoat:.90,
     clearcoatRoughness:.085,
     side:Number.isFinite(source.side)?source.side:THREE.FrontSide,
     transparent:!!source.transparent,
     opacity:Number.isFinite(source.opacity)?source.opacity:1,
     alphaTest:Number.isFinite(source.alphaTest)?source.alphaTest:0,
     vertexColors:!!source.vertexColors,
     depthTest:source.depthTest!==false,
     depthWrite:source.depthWrite!==false,
     toneMapped:source.toneMapped!==false
    });
   }
   ceramic.name='Suisui Duck · Smooth glazed ceramic';
   ceramic.userData={...(source.userData||{}),suisuiGlazedCeramic:true};
   ceramic.needsUpdate=true;
   return ceramic;
  };
  o.material=Array.isArray(o.material)?o.material.map(makeGlazed):makeGlazed(o.material);
  o.userData.smoothPorcelain=true;
  o.castShadow=true;o.receiveShadow=true;
 });
 root.userData=root.userData||{};
 root.userData.suisuiSmoothCeramicFinish=true;
 return root;
}
async function loadBundledDuckTemplate(){
 if(!loader||!BUNDLED_DUCK_GLB_BASE64)return false;
 try{
  $('duckModelStatus').textContent='Loading bundled model: dachangjing.glb…';
  const bytes=await takeModelBytes(BUNDLED_DUCK_GLB_BASE64);
  await new Promise((resolve,reject)=>{
   loader.parse(bytes,'',gltf=>{
    try{
     if(!gltf||!gltf.scene)throw new Error('The bundled GLB does not contain a displayable scene');
     duckTemplate=normaliseModel(gltf.scene,Math.PI);
     applySmoothCeramicDuckFinish(duckTemplate);
     window.suisuiDuckGuideTemplate=duckTemplate; // Reuse the same original Suisui Duck model used in Level 1 gameplay.
     $('duckModelStatus').textContent='Default model loaded: dachangjing.glb';
     resolve();
    }catch(error){reject(error)}
   },reject);
  });
  return true;
 }catch(error){
  console.error('Bundled Suisui Duck model failed to load:',error);
  $('duckModelStatus').textContent='Custom model unavailable. '+(error?.message||error);
  throw new Error('Suisui Duck model: '+(error?.message||error));
 }
}
window.addEventListener('beforeunload',()=>{if(cameraStream)cameraStream.getTracks().forEach(t=>t.stop());if(ritualHandStream)ritualHandStream.getTracks().forEach(t=>t.stop());cancelAnimationFrame(raf);cancelAnimationFrame(ritualHandRAF)});

// ---------------- Level 3: original Three.js-built royal sacrifice ceremony ----------------
// Architecture, vessels and offerings are native geometry; the guide character alone
// is the user's dedicated 第三关引导员.glb model loaded before init().
function mat(color,roughness=.75,metalness=0,extra={}){return new THREE.MeshStandardMaterial({color,roughness,metalness,...extra})}
function physical(color,roughness=.3,extra={}){return new THREE.MeshPhysicalMaterial({color,roughness,metalness:extra.metalness??0,clearcoat:extra.clearcoat??.18,clearcoatRoughness:extra.clearcoatRoughness??.22,...extra})}
function addBox(parent,name,size,position,material,opts={}){const mesh=new THREE.Mesh(new THREE.BoxGeometry(...size),material);mesh.name=name;mesh.position.set(...position);if(opts.rotation)mesh.rotation.set(...opts.rotation);mesh.castShadow=opts.castShadow!==false;mesh.receiveShadow=opts.receiveShadow!==false;parent.add(mesh);return mesh}
function addSphere(parent,name,scale,position,material,segments=32){const mesh=new THREE.Mesh(new THREE.SphereGeometry(1,segments,Math.max(16,segments>>1)),material);mesh.name=name;mesh.scale.set(...scale);mesh.position.set(...position);mesh.castShadow=true;mesh.receiveShadow=true;parent.add(mesh);return mesh}
function addCylinder(parent,name,rTop,rBottom,height,position,material,rotation=[0,0,0],segments=24){const mesh=new THREE.Mesh(new THREE.CylinderGeometry(rTop,rBottom,height,segments),material);mesh.name=name;mesh.position.set(...position);mesh.rotation.set(...rotation);mesh.castShadow=true;mesh.receiveShadow=true;parent.add(mesh);return mesh}
let level3Renderer=null,level3Scene=null,level3Camera=null,level3Root=null,level3RAF=0;
let level3Yaw=.58,level3Pitch=.32,level3Distance=42,level3Target=null;
let level3FinalShowcaseAnimating=false,level3FinalShowcaseActive=false,level3ShowcaseRAF=0,level3CinematicDOF=null;
let level3FinalFadeRAF=0,level3FinalFadeRecords=[],level3CenserOriginalRotationY=0,level3CenserIntroPending=false;
let level3OfferingActionBusy=false,level3OfferingShotTimer=0,level3OfferingShotToken=0;
let level3CenserIntroDelayTimer=0,level3RitualCautionTimer=0,level3RitualCautionActive=false;
let level3Pointer=null,level3Built=false,level3Official=null,level3Mats=null;
let level3Emperor=null,level3CourtOfficials=[],level3RitualItems={},level3CenserRoot=null,level3CenserSmoke=null,level3IncenseSticks=null,level3IncenseHolder=null,level3PrayerFlame=null,level3PrayerScroll=null,level3PaperOfferings=null;
let level3RitualStep=0,level3RitualBusy=false,level3RitualNoticeTimer=0,level3MouseRaycaster=null,level3MouseNDC=null;
// Stage 1 uses the mouse. At the start of stage 2 the guide offers one
// choice, which applies only to stages 2–5 (indices 1–4).
let level3StepInputMode='mouse',level3InputChoicePending=false,level3ChoosingCamera=false;
function level3IsOfferingModeStage(){return level3RitualStep>=1&&level3RitualStep<=4;}
function level3CanUseInput(source){
 if(!level3IsOfferingModeStage())return source==='mouse';
 return !level3InputChoicePending && !level3ChoosingCamera && level3StepInputMode===source;
}
function level3SyncInputModeUI(){
 const overlay=$('level3SceneOverlay'),choice=$('level3InputModeChoice'),download=$('level3DownloadMarkersDock'),changeButton=$('level3ChangeModeBtn');
 const inOfferingStage=level3IsOfferingModeStage();
 const choosing=level3InputChoicePending&&inOfferingStage;
 // The first mode choice is made inside the speech bubble. After that the
 // Change mode button is available only during offering stages 2–5.
 if(changeButton){
  changeButton.hidden=!inOfferingStage||choosing||level3ChoosingCamera;
  changeButton.disabled=!!(level3RitualBusy||level3OfferingActionBusy);
 }
 // Only show the download when camera recognition was chosen for steps 2–5.
 if(download)download.hidden=!(level3IsOfferingModeStage()&&level3StepInputMode==='marker'&&!choosing);
 if(choice){choice.hidden=!choosing;choice.setAttribute('aria-hidden',choosing?'false':'true');}
 if(overlay){
  overlay.classList.toggle('l3-choice-open',choosing);
  overlay.classList.toggle('l3-offering-marker-mode',level3IsOfferingModeStage()&&level3StepInputMode==='marker'&&!choosing);
 }
 level3PositionClickHint();
}
async function level3ChooseStepInput(mode){
 if(!level3InputChoicePending||!level3IsOfferingModeStage()||level3ChoosingCamera||!['mouse','marker'].includes(mode))return;
 level3InputChoicePending=false;
 level3StepInputMode=mode;
 level3SyncInputModeUI();
 level3UpdateRitualUI();
 if(mode==='marker'){
  level3ChoosingCamera=true;
  level3SetNotice('Starting camera recognition for steps 2–5…');
  const enabled=await level3StartMarkerCamera();
  level3ChoosingCamera=false;
  // Guard against leaving or resetting while camera permission is pending.
  if(currentLevel!==3||!level3IsOfferingModeStage()||level3StepInputMode!=='marker'){
   if(enabled)level3StopMarkerCamera();return;
  }
  if(!enabled){
   level3StepInputMode='mouse';
   level3InputChoicePending=true;
   level3SetNotice(level3MarkerLastStartError||'Camera unavailable. Try again or choose Mouse.');
   level3SetMarkerStatus(level3MarkerLastStartError||'Camera unavailable. Choose Mouse or retry.','error');
  }else level3SetNotice('Camera ready! Follow the current marker prompt.');
 }else{
  level3StopMarkerCamera();
  level3SetNotice('Mouse mode selected. Click the currently glowing offering.');
 }
 level3SyncInputModeUI();
 level3UpdateRitualUI();
 level3ShowRitualDuckGuide('step',level3RitualStep);
}
// Reopen the same two options used on first entering Step 2, without losing
// ritual progress or restarting the current step.
function level3ReopenInputChoice(){
 if(currentLevel!==3||!level3IsOfferingModeStage()||level3InputChoicePending||
    level3ChoosingCamera||level3RitualBusy||level3OfferingActionBusy||level3CenserIntroPending)return;
 if(level3MarkerCameraActive)level3StopMarkerCamera();
 level3InputChoicePending=true;
 window.level3DuckSpriteClearFeedback?.();
 window.level3SetDuckSpritePose?.('idle');
 level3SyncInputModeUI();
 level3UpdateRitualUI();
 level3ShowRitualDuckGuide('step',level3RitualStep);
}

let level3EmperorFadeRAF=0,level3EmperorOpacity=1;
let level3MarkerLastStartError='',level3MarkerStream=null,level3MarkerDetector=null,level3MarkerRAF=0,level3MarkerCameraActive=false,level3MarkerLastId=-1,level3MarkerStableFrames=0,level3MarkerLastActionAt=0,level3MarkerLastMessageAt=0,level3MarkerRequireRemoval=false,level3MarkerRejectedId=-1,level3MarkerAbsentSince=0;
const LEVEL3_MARKER_REARM_ABSENCE_MS=850; // Require a clear, sustained camera exit before the same code can scan again.
let level3AudioContext=null,level3DuckGuideTimer=0;
const LEVEL3_DUCK_RITUAL_GUIDES=[
 {title:'The Procession Begins',text:'The emperor advances along the central path and takes his place before the altar. This formal entrance opens the ceremony.'},
 {title:'Welcome the Spirits with Incense',text:'Incense was presented before the ancestral tablets as a gesture of reverence and invitation. Place it in the bronze censer to begin the offerings.'},
 {title:'Present Jade and Silk',text:'Ming ritual records list jade and silk among formal sacrificial gifts. They are offered with care as signs of respect.'},
 {title:'Present the Sacrificial Offerings',text:'Prepared meat and grain represent food from the land. Arrange both offerings on the altar as part of the ceremonial presentation.'},
 {title:'Make Three Libations',text:'Wine is presented in a formal sequence. Offer the three cups one by one, keeping to the prescribed order.'},
 {title:'Bow and Read the Prayer',text:'The emperor and court officials bow together before the ancestral tablets. The ritual prayer is read to express reverence and make the ceremonial petition.'},
 {title:'Send Off the Spirits',text:'After the prayer is read, the written prayer and designated paper offerings are burned. The rising smoke marks the sending-off portion of this reconstructed rite.'},
 {title:'Withdraw with Reverence',text:'The emperor withdraws along the central path as the ceremony concludes. The censer remains for a final close-up, preserving the ritual’s central symbol.'}
];
const LEVEL3_MARKER_CODES=[0x18e6bbe,0xe1a7b4,0x3bd3d4,0x3d5ec];
const LEVEL3_RITUAL_STEPS=[
 {title:'Emperor Enters the Altar',description:'The emperor, dressed in ceremonial robes, enters the open-air altar ground along the central processional path.',intro:'Click the highlighted emperor to begin the procession.',button:'Begin Procession'},
 {title:'Welcome the Spirits · Offer Incense',description:'With ceremonial music playing, the emperor presents incense before the ancestral spirit tablets. Place the incense into the central bronze censer.',intro:'Click the glowing incense or scan ID3.',items:[['incense','Place Incense']]},
 {title:'Present Jade and Silk',description:'Offer a jade bi disc and a length of silk as signs of respect. Place both ritual gifts on the central altar table.',intro:'Click the glowing jade, then the silk. Camera: scan ID4 separately for each.',items:[['jade','Present Jade Bi'],['silk','Present Silk']]},
 {title:'Present the Sacrificial Offerings',description:'',intro:'Click the glowing meat, then the grain. Camera: scan ID5 separately for each.',items:[['meat','Offer Meat'],['grain','Offer Grain']]},
 {title:'Three Libations',description:'The emperor makes three formal wine offerings, one after another, before the ancestral tablets.',intro:'Click the glowing wine cups in order. Camera: scan ID6 separately for each.',items:[['cup1','Pour First Cup'],['cup2','Pour Second Cup'],['cup3','Pour Third Cup']]},
 {title:'Bow and Pray',description:'The emperor and court officials bow together. A ritual prayer is read aloud to express gratitude and seek blessings.',intro:'Click the glowing emperor to begin the bowing.',button:'Lead the Bowing'},
 {title:'Send Off the Spirits · Burn the Prayer',description:'Ceremonial music sends the spirits on their way. The written prayer and designated folded paper offerings are burned in the ritual brazier.',intro:'Click the glowing prayer scroll to start the sending-off rite.',button:'Burn the Prayer'},
 {title:'Ceremony Ends · Withdraw',description:'The offerings are respectfully removed. The emperor leaves the altar along the central route and the ceremony is complete.',intro:'Click the glowing emperor to finish the ceremony.',button:'Withdraw & Complete'}
];

function level3AddFace(parent,name,points,material){
 const geometry=new THREE.BufferGeometry();
 const vertices=[];
 points.forEach(p=>vertices.push(p[0],p[1],p[2]));
 geometry.setAttribute('position',new THREE.Float32BufferAttribute(vertices,3));
 geometry.setIndex(points.length===3?[0,1,2]:[0,1,2,0,2,3]);
 geometry.computeVertexNormals();
 const mesh=new THREE.Mesh(geometry,material);mesh.name=name;mesh.castShadow=true;mesh.receiveShadow=true;parent.add(mesh);return mesh;
}
function level3Rod(parent,name,a,b,radius,material){
 const av=new THREE.Vector3(...a),bv=new THREE.Vector3(...b),delta=bv.clone().sub(av);
 const mesh=new THREE.Mesh(new THREE.CylinderGeometry(radius,radius,delta.length(),10),material);
 mesh.name=name;mesh.position.copy(av.add(bv).multiplyScalar(.5));
 mesh.quaternion.setFromUnitVectors(new THREE.Vector3(0,1,0),delta.normalize());
 mesh.castShadow=true;mesh.receiveShadow=true;parent.add(mesh);return mesh;
}
function level3CurveRod(parent,name,points,radius,material,segments=32){
 const curve=new THREE.CatmullRomCurve3(points.map(p=>new THREE.Vector3(p[0],p[1],p[2])));
 const mesh=new THREE.Mesh(new THREE.TubeGeometry(curve,segments,radius,7,false),material);
 mesh.name=name;mesh.castShadow=true;mesh.receiveShadow=true;parent.add(mesh);return mesh;
}
function level3AddRoof(parent,name,cx,cz,width,depth,eaveY,ridgeY,ridgeLength){
 const roofMat=level3Mats.roof,edgeMat=level3Mats.roofEdge;
 const ridgeRatio=Math.min(.88,ridgeLength/width),edgeLift=Math.min(.72,width*.035);
 const roofY=(u,v)=>{
  const ax=Math.abs(u),av=Math.abs(v),hipX=Math.max(0,(ax-ridgeRatio)/(1-ridgeRatio));
  const slope=Math.max(av,hipX);
  const lifted=edgeLift*Math.max(Math.pow(ax,8)*Math.pow(av,2.4),.78*Math.pow(av,8)*Math.pow(hipX,1.8));
  return ridgeY-(ridgeY-eaveY)*slope+lifted;
 };
 // A subdivided roof shell creates the gentle sweep and lifted corners seen on
 // traditional Chinese hip roofs, instead of a flat pyramid-like canopy.
 const nx=36,nz=24,positions=[],indices=[];
 for(let iz=0;iz<=nz;iz++){
  const v=-1+2*iz/nz;
  for(let ix=0;ix<=nx;ix++){
   const u=-1+2*ix/nx;
   positions.push(cx+u*width/2,roofY(u,v),cz+v*depth/2);
  }
 }
 for(let iz=0;iz<nz;iz++)for(let ix=0;ix<nx;ix++){
  const a=iz*(nx+1)+ix,b=a+1,c=a+nx+1,d=c+1;
  indices.push(a,c,b,b,c,d);
 }
 const geometry=new THREE.BufferGeometry();
 geometry.setAttribute('position',new THREE.Float32BufferAttribute(positions,3));geometry.setIndex(indices);geometry.computeVertexNormals();
 const shell=new THREE.Mesh(geometry,roofMat);shell.name=name+' continuous curved glazed-tile roof';shell.castShadow=true;shell.receiveShadow=true;parent.add(shell);
 // Individually segmented glazed tiles follow the curved hip surface. A single indexed
 // mesh keeps the extra geometry inexpensive while the small seams catch natural light.
 const tilePositions=[],tileColors=[],tileIndices=[];
 const tilesX=Math.max(16,Math.round(width*1.55)),tilesZ=Math.max(11,Math.round(depth*1.38));
 const tilePalette=['#a9823e','#c19a50','#aa8139','#d0ad63','#b58d47'];
 for(let iz=0;iz<tilesZ;iz++)for(let ix=0;ix<tilesX;ix++){
  // Narrow joints expose the dark bedding layer between overlapping glazed tiles.
  const u0=-1+2*(ix+.055)/tilesX,u1=-1+2*(ix+.945)/tilesX;
  const v0=-1+2*(iz+.045)/tilesZ,v1=-1+2*(iz+.955)/tilesZ;
  const tint=new THREE.Color(tilePalette[(ix*7+iz*11+(ix*iz)%5)%tilePalette.length]);
  const jitter=.91+((ix*13+iz*17)%9)*.016;tint.multiplyScalar(jitter);
  const base=tilePositions.length/3;
  // Each tile is a shallow barrel-shaped ceramic piece: a 3x3 curved top,
  // a lower back face and narrow edge walls create visible thickness.
  for(let layer=0;layer<2;layer++){
   for(let row=0;row<3;row++)for(let col=0;col<3;col++){
    const u=u0+(u1-u0)*(col/2),v=v0+(v1-v0)*(row/2);
    const across=-1+col,barrel=.026*(1-across*across);
    const y=roofY(u,v)+.018+barrel-(layer?.018:0);
    tilePositions.push(cx+u*width/2,y,cz+v*depth/2);
    const shade=layer?.76:1;tileColors.push(tint.r*shade,tint.g*shade,tint.b*shade);
   }
  }
  for(let row=0;row<2;row++)for(let col=0;col<2;col++){
   const a=base+row*3+col,b=a+1,c=a+3,d=c+1;
   tileIndices.push(a,c,b,b,c,d);
   const ba=a+9,bb=b+9,bc=c+9,bd=d+9;
   tileIndices.push(ba,bb,bc,bb,bd,bc);
  }
  const edgePairs=[[base,base+1],[base+1,base+2],[base+2,base+5],[base+5,base+8],[base+8,base+7],[base+7,base+6],[base+6,base+3],[base+3,base]];
  edgePairs.forEach(([a,b])=>{const ba=a+9,bb=b+9;tileIndices.push(a,ba,b,b,ba,bb);});
 }
 const tileGeometry=new THREE.BufferGeometry();
 tileGeometry.setAttribute('position',new THREE.Float32BufferAttribute(tilePositions,3));
 tileGeometry.setAttribute('color',new THREE.Float32BufferAttribute(tileColors,3));
 tileGeometry.setIndex(tileIndices);tileGeometry.computeVertexNormals();
 const tileMaterial=new THREE.MeshPhysicalMaterial({color:0xffffff,vertexColors:true,roughness:.66,metalness:0,clearcoat:.16,clearcoatRoughness:.42,side:THREE.DoubleSide,envMapIntensity:.48});
 const glazedTiles=new THREE.Mesh(tileGeometry,tileMaterial);glazedTiles.name=name+' individual curved, thick glazed roof tiles';glazedTiles.castShadow=true;glazedTiles.receiveShadow=true;parent.add(glazedTiles);
 // Curved, dark-gold eave fascia and hip ridges articulate the roof silhouette.
 for(const sign of [-1,1]){
  const edge=[];for(let i=0;i<=28;i++){const u=-1+2*i/28;edge.push([cx+u*width/2,roofY(u,sign),cz+sign*depth/2]);}
  level3CurveRod(parent,name+' curved '+(sign>0?'front':'rear')+' eave fascia',edge,.082,edgeMat,52);
  for(let row=1;row<=6;row++){
   const v=sign*row/7,course=[];for(let i=0;i<=24;i++){const u=-1+2*i/24;course.push([cx+u*width/2,roofY(u,v)+.014,cz+v*depth/2]);}
   level3CurveRod(parent,name+' glazed tile course '+sign+' '+row,course,.018,edgeMat,42);
  }
 }
 for(const sign of [-1,1]){
  const edge=[];for(let i=0;i<=24;i++){const v=-1+2*i/24;edge.push([cx+sign*width/2,roofY(sign,v),cz+v*depth/2]);}
  level3CurveRod(parent,name+' side eave fascia '+sign,edge,.073,edgeMat,44);
 }
 // Raised ridge cap and four hip ridges, following the upturned roof corners.
 level3Rod(parent,name+' main ridge cap',[cx-ridgeLength/2,ridgeY+.075,cz],[cx+ridgeLength/2,ridgeY+.075,cz],.105,edgeMat);
 for(const sx of [-1,1])for(const sz of [-1,1]){
  const points=[];for(let i=0;i<=10;i++){
   const t=i/10,u=sx*(ridgeRatio+(1-ridgeRatio)*t),v=sz*t;
   points.push([cx+u*width/2,roofY(u,v)+.045,cz+v*depth/2]);
  }
  level3CurveRod(parent,name+' raised hip ridge '+sx+' '+sz,points,.064,edgeMat,24);
  const finial=addSphere(parent,name+' gilded upturned eave tip',[.16,.14,.16],points[points.length-1],level3Mats.gold,16);
  finial.position.y+=.045;
 }
 // Small ridge beasts and gold ridge studs reference traditional roof-ridge ornaments.
 for(const side of [-1,1]){
  const x=cx+side*ridgeLength/2;
  addSphere(parent,name+' ridge-end chiwen ornament',[.24,.16,.18],[x,ridgeY+.18,cz],level3Mats.gold,20);
  const horn=addSphere(parent,name+' ridge-end ornament crest',[.09,.18,.09],[x+side*.08,ridgeY+.30,cz],level3Mats.roofEdge,14);horn.rotation.z=-side*.45;
 }
 for(let i=1;i<=5;i++){
  const x=cx-ridgeLength/2+ridgeLength*i/6;
  addSphere(parent,name+' ridge decorative stud',[.075,.065,.075],[x,ridgeY+.12,cz],level3Mats.gold,12);
 }
}
function level3AddPillar(parent,name,x,z,baseY,height,radius=.20){
 addCylinder(parent,name+' red lacquer column',radius*.94,radius,height,[x,baseY+height/2,z],level3Mats.red, [0,0,0],36);
 addCylinder(parent,name+' stepped pale stone foot',radius*1.42,radius*1.42,.12,[x,baseY+.06,z],level3Mats.stoneLight,[0,0,0],32);
 addCylinder(parent,name+' carved stone plinth upper ring',radius*1.22,radius*1.30,.10,[x,baseY+.17,z],level3Mats.stone,[0,0,0],32);
 addCylinder(parent,name+' lower gilt collar',radius*1.055,radius*1.055,.055,[x,baseY+.25,z],level3Mats.gold,[0,0,0],32);
 addCylinder(parent,name+' gilded capital',radius*1.32,radius*1.08,.14,[x,baseY+height-.045,z],level3Mats.gold,[0,0,0],32);
 // Fine lacquer flutes give the large red columns a carved, crafted profile.
 for(let i=0;i<8;i++){
  const a=i*Math.PI/4,fx=x+Math.cos(a)*radius*.965,fz=z+Math.sin(a)*radius*.965;
  addCylinder(parent,name+' subtle vertical column flute '+i,.010,.010,height*.76,[fx,baseY+height*.51,fz],level3Mats.redDark,[0,0,0],8);
 }
}
function level3BuildMainHall(parent){
 const cx=0,cz=-6.4;
 addBox(parent,'Main hall lower stone terrace',[15.8,.72,11.3],[cx,.36,cz],level3Mats.stone);
 addBox(parent,'Main hall terrace top course',[15.2,.16,10.7],[cx,.78,cz],level3Mats.stoneLight);
 addBox(parent,'Main hall timber floor substructure',[13.2,.28,9.2],[cx,.98,cz],level3Mats.woodDark);
 addBox(parent,'Main hall dark seams below timber boards',[12.92,.055,8.95],[cx,1.15,cz],level3Mats.woodDark);
 const floorBoardPalette=['#8e6d49','#9b7650','#80603f','#a17d54','#896746'];
 for(let row=0;row<11;row++){
  const z=cz-4.02+row*.804, joint=row%2?1.62:0, left=-6.42, right=6.42, split=joint;
  const boards=[[left,split],[split,right]];
  boards.forEach(([a,b],part)=>{
   const length=b-a-.028;if(length<.1)return;
   const boardMat=level3Mats.wood.clone();boardMat.color.set(floorBoardPalette[(row*3+part)%floorBoardPalette.length]);boardMat.roughness=.72;boardMat.needsUpdate=true;
   addBox(parent,'Main hall individually laid timber floor board '+row+' '+part,[length,.032,.775],[(a+b)/2,1.184,z],boardMat);
  });
 }
 // The open ceremonial façade is framed by red lacquer columns and dark green beams.
 const frontZ=cz+4.05,backZ=cz-4.05,baseY=1.17,colH=2.75;
 [-5.55,-2.78,0,2.78,5.55].forEach((x,i)=>{
  level3AddPillar(parent,'Hall front colonnade '+i,x,frontZ,baseY,colH,.23);
  level3AddPillar(parent,'Hall rear colonnade '+i,x,backZ,baseY,colH,.23);
 });
 [-2.7,0,2.7].forEach((z,i)=>{
  level3AddPillar(parent,'Hall west side colonnade '+i,-5.55,cz+z,baseY,colH,.22);
  level3AddPillar(parent,'Hall east side colonnade '+i,5.55,cz+z,baseY,colH,.22);
 });
 addBox(parent,'Hall front green crossbeam',[12.2,.32,.42],[0,4.02,frontZ],level3Mats.greenBeam);
 addBox(parent,'Hall rear green crossbeam',[12.2,.32,.42],[0,4.02,backZ],level3Mats.greenBeam);
 addBox(parent,'Hall left side crossbeam',[.42,.32,8.5],[-5.55,4.02,cz],level3Mats.greenBeam);
 addBox(parent,'Hall right side crossbeam',[.42,.32,8.5],[5.55,4.02,cz],level3Mats.greenBeam);
 addBox(parent,'Hall rear vermilion wall',[11.0,2.45,.28],[0,2.45,backZ+.18],level3Mats.redDark);
 addBox(parent,'Hall west side wall',[.22,2.25,6.8],[-5.6,2.42,cz],level3Mats.redDark);
 addBox(parent,'Hall east side wall',[.22,2.25,6.8],[5.6,2.42,cz],level3Mats.redDark);
 // Complete the main-hall front elevation: plaster infill walls flank a framed central doorway.
 // The lower plinths and upper frieze visually tie the wall bays into the red-and-green timber frame.
 for(const side of [-1,1]){
  const wallX=side*4.16,wallZ=frontZ-.015;
  addBox(parent,'Main hall front plaster wall wing '+side,[2.72,2.42,.30],[wallX,2.42,wallZ],level3Mats.wall);
  addBox(parent,'Main hall wall wing stone plinth '+side,[2.88,.30,.42],[wallX,1.30,frontZ+.015],level3Mats.stoneLight);
  addBox(parent,'Main hall wall wing timber sill '+side,[2.82,.12,.36],[wallX,3.64,frontZ+.015],level3Mats.greenBeam);
  // A dark inset lattice window breaks up each solid wall bay without opening a gap in the facade.
  addBox(parent,'Main hall lattice window dark inset '+side,[1.28,.78,.075],[wallX,2.72,frontZ+.166],level3Mats.greenBeam);
  addBox(parent,'Main hall lattice window upper frame '+side,[1.42,.075,.09],[wallX,3.12,frontZ+.218],level3Mats.gold);
  addBox(parent,'Main hall lattice window lower frame '+side,[1.42,.075,.09],[wallX,2.32,frontZ+.218],level3Mats.gold);
  for(let col=-2;col<=2;col++)addBox(parent,'Main hall window vertical lattice '+side+' '+col,[.045,.70,.075],[wallX+col*.25,2.72,frontZ+.235],level3Mats.woodDark);
  for(let row=-1;row<=1;row++)addBox(parent,'Main hall window horizontal lattice '+side+' '+row,[1.22,.045,.075],[wallX,2.72+row*.22,frontZ+.235],level3Mats.woodDark);
  addBox(parent,'Main hall front wall outer red pilaster '+side,[.20,2.65,.36],[side*5.55,2.48,frontZ+.02],level3Mats.redDark);
 }
 // A continuous lintel closes the space above the doorway; the original plaque remains visible above it.
 addBox(parent,'Main hall central doorway upper plaster transom',[5.44,.40,.30],[0,3.80,frontZ-.015],level3Mats.wall);
 addBox(parent,'Main hall doorway upper green lintel',[5.72,.17,.42],[0,4.08,frontZ+.015],level3Mats.greenBeam);
 for(const side of [-1,1]){
  addBox(parent,'Main hall central doorway stone jamb '+side,[.24,2.52,.44],[side*2.73,2.43,frontZ+.02],level3Mats.stoneLight);
  addBox(parent,'Main hall central doorway gilded jamb line '+side,[.055,2.38,.055],[side*2.58,2.43,frontZ+.258],level3Mats.gold);
 }
 // Paired vermilion door leaves now close the central opening. Each leaf has raised panels,
 // timber rails and a shared pair of gilded ring handles facing the courtyard.
 for(const side of [-1,1]){
  const doorGroup=new THREE.Group();doorGroup.name='Closed carved main hall double door '+side;doorGroup.position.set(side*1.34,2.42,frontZ+.105);doorGroup.rotation.y=0;parent.add(doorGroup);
  addBox(doorGroup,'Main hall red lacquer door leaf',[2.64,2.40,.17],[0,0,0],level3Mats.door);
  for(const x of [-1,1])addBox(doorGroup,'Main hall door vertical timber stile '+x,[.075,2.30,.065],[x*1.25,0,.116],level3Mats.gold);
  for(const y of [-1,1])addBox(doorGroup,'Main hall door horizontal timber rail '+y,[2.50,.075,.065],[0,y*1.12,.116],level3Mats.gold);
  for(const y of [-.55,.52]){
   addBox(doorGroup,'Main hall raised door panel shadow '+y,[1.82,.82,.055],[0,y,.116],level3Mats.redDark);
   addBox(doorGroup,'Main hall raised door panel inset '+y,[1.62,.64,.045],[0,y,.153],level3Mats.door);
   addBox(doorGroup,'Main hall door panel gold top line '+y,[1.44,.025,.035],[0,y+.29,.181],level3Mats.gold);
   addBox(doorGroup,'Main hall door panel gold bottom line '+y,[1.44,.025,.035],[0,y-.29,.181],level3Mats.gold);
  }
  const handle=new THREE.Mesh(new THREE.TorusGeometry(.105,.026,10,24),level3Mats.gold);
  handle.position.set(-side*1.05,-.05,.205);handle.castShadow=true;doorGroup.add(handle);
  addSphere(doorGroup,'Main hall door handle central boss',[.07,.07,.035],[-side*1.05,-.05,.216],level3Mats.gold,18);
 }
 addBox(parent,'Imperial hall plaque',[3.35,.55,.15],[0,4.16,frontZ+.235],level3Mats.plaque);
 addBox(parent,'Plaque gold border',[3.48,.07,.18],[0,4.43,frontZ+.245],level3Mats.gold);
 // Broad stone steps lead up from the central courtyard.
 for(let i=0;i<4;i++){
  const h=1.12-.28*i,z=-.35+i*.58;
  addBox(parent,'Central ceremonial stair '+i,[6.1,h,1.12],[0,h/2,z],i%2?level3Mats.stoneLight:level3Mats.stone);
 }
 // Layered green-and-red dougong bracket sets sit above the columns and
 // visibly support the projecting eaves, following traditional timber framing.
 for(const x of [-5.55,-2.78,0,2.78,5.55]){
  for(const sideZ of [frontZ,backZ]){
   addBox(parent,'Dougong lower cantilever arm',[.56,.13,.74],[x,3.83,sideZ],level3Mats.greenBeam);
   addBox(parent,'Dougong red bearing block',[.38,.20,.38],[x,3.98,sideZ],level3Mats.redDark);
   addBox(parent,'Dougong upper cross arm',[.78,.12,.58],[x,4.10,sideZ],level3Mats.greenBeam);
   addBox(parent,'Dougong gilded trim',[.72,.045,.54],[x,4.18,sideZ],level3Mats.gold);
   addSphere(parent,'Dougong gold boss',[.065,.065,.065],[x,4.21,sideZ+.22],level3Mats.gold,12);
  }
 }
 // Repeated brass door bosses and a carved frame bring the central doors closer
 // to the studded vermilion doors of a formal palace hall.
 for(const side of [-1,1]){
  for(let row=0;row<3;row++)for(let col=0;col<3;col++){
   addSphere(parent,'Main hall door brass boss',[.055,.055,.035],[side*1.28+side*(col-1)*.57,1.72+row*.62,frontZ+.222],level3Mats.gold,12);
  }
 }
 // Small carved balustrades and corner posts.
 for(const x of [-3.25,3.25]){
  addBox(parent,'Terrace balustrade base',[.24,.38,2.6],[x,1.37,-.6],level3Mats.stoneLight);
  for(let i=0;i<4;i++)addCylinder(parent,'Balustrade spindle',.07,.09,.55,[x,1.82,-1.55+i*.65],level3Mats.stoneLight,[0,0,0],12);
  addSphere(parent,'Balustrade finial',[.16,.16,.16],[x,2.13,-1.85],level3Mats.stoneLight,16);
 }
 level3AddRoof(parent,'Main double-eaved golden hip roof',0,cz,15.2,10.9,4.25,6.75,8.7);
 // A smaller upper eave adds the layered silhouette of a formal imperial hall.
 addBox(parent,'Upper roof timber fascia',[9.9,.22,7.2],[0,5.12,cz],level3Mats.greenBeam);
 level3AddRoof(parent,'Upper golden roof',0,cz,11.0,7.9,5.25,7.28,6.1);
 // Corner brackets and restrained ornamental details under the eaves.
 for(const x of [-5.6,-2.8,0,2.8,5.6]){
  addBox(parent,'Painted bracket under eave',[.34,.38,.34],[x,3.84,frontZ-.05],level3Mats.greenBeam,{rotation:[0,0,(x===0?0:(x<0?-.1:.1))]});
  addSphere(parent,'Gold bracket boss',[.09,.09,.09],[x,3.84,frontZ+.18],level3Mats.gold,12);
 }
}
function level3BuildGate(parent){
 const z=13.35;
 addBox(parent,'Southern gatehouse stone base',[11.6,.62,4.7],[0,.31,z],level3Mats.stone);
 addBox(parent,'Gatehouse plinth upper course',[11.1,.14,4.3],[0,.69,z],level3Mats.stoneLight);
 // Two wings leave a tall central passage open.
 addBox(parent,'Gatehouse west wing',[3.0,2.5,.52],[-4.15,1.98,z-1.15],level3Mats.redDark);
 addBox(parent,'Gatehouse east wing',[3.0,2.5,.52],[4.15,1.98,z-1.15],level3Mats.redDark);
 for(const x of [-2.55,-1.55,1.55,2.55])level3AddPillar(parent,'Gate red pillar '+x,x,z-1.0,.76,2.75,.20);
 addBox(parent,'Gate passage lintel',[5.1,.62,.9],[0,3.30,z-1.0],level3Mats.greenBeam);
 addBox(parent,'Gatehouse upper wall',[9.8,1.0,3.45],[0,3.62,z],level3Mats.red);
 addBox(parent,'Gatehouse balcony stone',[10.5,.2,4.0],[0,4.18,z],level3Mats.stoneLight);
 for(const x of [-4.7,-2.55,0,2.55,4.7]){
  addBox(parent,'Gatehouse dougong lower arm',[.52,.12,.62],[x,4.35,z-1.1],level3Mats.greenBeam);
  addBox(parent,'Gatehouse dougong red block',[.34,.18,.34],[x,4.49,z-1.1],level3Mats.redDark);
  addBox(parent,'Gatehouse dougong upper arm',[.70,.11,.52],[x,4.60,z-1.1],level3Mats.greenBeam);
  addBox(parent,'Gatehouse dougong gold trim',[.64,.04,.48],[x,4.67,z-1.1],level3Mats.gold);
 }
 level3AddRoof(parent,'Southern ceremonial gate roof',0,z,12.2,6.2,4.65,6.55,6.8);
 // Tall corner finials and the dark central gate tunnel.
 addBox(parent,'Gate passage dark interior',[2.55,2.9,.08],[0,1.95,z-1.43],level3Mats.dark);
 for(const x of [-4.7,4.7]){
  addCylinder(parent,'Gate flag pole',.045,.055,3.0,[x,6.0,z],level3Mats.gold,[0,0,0],12);
  const flag=addBox(parent,'Gate silk banner',[1.0,1.25,.035],[x-.42,6.45,z],level3Mats.banner);
  flag.rotation.z=.04;
  addSphere(parent,'Gate finial cap',[.12,.18,.12],[x,7.55,z],level3Mats.gold,14);
 }
}
function level3BuildCoveredWalkways(parent){
 for(const side of [-1,1]){
  const x=side*17.25;
  for(let i=0;i<9;i++){
   const z=-12.4+i*3.1;
   level3AddPillar(parent,'Covered walkway '+side+' pillar '+i,x,z,.05,3.05,.17);
   addBox(parent,'Walkway column foot',[.58,.18,.58],[x,.14,z],level3Mats.stoneLight);
  }
  addBox(parent,'Covered gallery roof',[2.5,.24,25.4],[x,3.22,0],level3Mats.greenBeam);
  addBox(parent,'Covered gallery roof tile cap',[2.78,.12,25.7],[x,3.39,0],level3Mats.roof);
  for(let i=0;i<8;i++)addBox(parent,'Gallery beam '+side+' '+i,[2.42,.14,.16],[x,3.0,-10.85+i*3.1],level3Mats.woodDark);
 }
}
function level3BuildLion(parent,x,z,flip=1){
 const base=new THREE.Group();base.position.set(x,0,z);base.scale.x=flip;base.name='Hand-built imperial guardian lion';parent.add(base);
 addBox(base,'Lion square plinth',[1.65,.58,1.55],[0,.29,0],level3Mats.stoneLight);
 addBox(base,'Lion carved upper plinth',[1.38,.18,1.3],[0,.67,0],level3Mats.stone);
 addSphere(base,'Lion seated body',[.54,.66,.48],[0,1.27,0],level3Mats.lion,32);
 addSphere(base,'Lion chest',[.46,.48,.42],[0,1.35,.24],level3Mats.lionLight,32);
 addSphere(base,'Lion head',[.48,.48,.43],[0,1.88,.12],level3Mats.lion,32);
 addSphere(base,'Lion muzzle',[.30,.22,.27],[0,1.76,.46],level3Mats.lionLight,24);
 addSphere(base,'Lion nose',[.11,.08,.08],[0,1.88,.68],level3Mats.lionDark,16);
 for(const sx of [-1,1]){
  addSphere(base,'Lion eye socket',[.13,.14,.06],[sx*.22,1.98,.45],level3Mats.lionDark,16);
  addSphere(base,'Lion gilded eye',[.055,.055,.035],[sx*.22,2.0,.51],level3Mats.gold,12);
  addSphere(base,'Lion ear',[.16,.18,.14],[sx*.39,2.16,.05],level3Mats.lionLight,16);
  for(let j=0;j<3;j++)addSphere(base,'Lion mane curl',[.14,.15,.12],[sx*(.42-j*.055),1.55+j*.22,-.18],level3Mats.lionLight,16);
  addSphere(base,'Lion paw',[.25,.17,.27],[sx*.32,.82,.45],level3Mats.lionLight,20);
 }
 const tail=level3Rod(base,'Lion curled tail',[0,1.15,-.35],[.32,1.52,-.53],.095,level3Mats.lionDark);
 const tailTip=addSphere(base,'Lion tail tip',[.13,.13,.13],[.32,1.52,-.53],level3Mats.lionLight,14);
 return base;
}
function level3BuildBronzeCauldron(parent,x,z){
 const g=new THREE.Group();g.position.set(x,0,z);g.name='Original Three.js bronze ritual cauldron';parent.add(g);
 addCylinder(g,'Bronze tripod cauldron body',.58,.78,.88,[0,1.04,0],level3Mats.bronze,[0,0,0],48);
 addCylinder(g,'Cauldron flared rim',.79,.76,.13,[0,1.51,0],level3Mats.bronzeLight,[0,0,0],48);
 addCylinder(g,'Cauldron dark open mouth',.61,.61,.025,[0,1.585,0],level3Mats.dark,[0,0,0],48);
 for(const side of [-1,1]){
  const h=new THREE.Mesh(new THREE.TorusGeometry(.22,.065,12,32,Math.PI),level3Mats.bronzeLight);
  h.position.set(side*.70,1.35,0);h.rotation.z=side*Math.PI/2;h.castShadow=true;g.add(h);
  const leg=addBox(g,'Cauldron tripod leg',[.20,.62,.22],[side*.45,.35,0],level3Mats.bronze);leg.rotation.z=side*.20;
 }
 addCylinder(g,'Cauldron decorative waist band',.72,.72,.08,[0,1.14,0],level3Mats.bronzeLight,[0,0,0],48);
 for(let i=0;i<8;i++){
  const a=i*Math.PI/4;addSphere(g,'Cauldron raised boss',[.07,.07,.07],[Math.cos(a)*.73,1.18,Math.sin(a)*.73],level3Mats.gold,12);
 }
}
function level3BuildPond(parent,cx=10.1,cz=-5.2){
 const w=5.2,d=5.7,side=Math.sign(cx)||1;
 addBox(parent,'Symmetrical lotus pond stone basin',[w+.55,.46,d+.55],[cx,.06,cz],level3Mats.stone);
 addBox(parent,'Symmetrical lotus pond pale coping',[w+.25,.16,d+.25],[cx,.32,cz],level3Mats.stoneLight);
 const water=new THREE.Mesh(new THREE.PlaneGeometry(w,d),level3Mats.water);water.rotation.x=-Math.PI/2;water.position.set(cx,.415,cz);water.receiveShadow=true;parent.add(water);
 const positions=[[-1.55,-1.65],[-.65,-1.15],[.55,-1.8],[1.45,-.9],[-1.25,.15],[-.15,.45],[1.15,.75],[-.75,1.55],[.65,1.65]];
 positions.forEach(([dx,dz],i)=>{const x=cx+side*dx,z=cz+dz,r=.22+(i%3)*.045;const leaf=new THREE.Mesh(new THREE.CircleGeometry(r,24,0,Math.PI*1.65),level3Mats.lotusLeaf);leaf.rotation.x=-Math.PI/2;leaf.position.set(x,.435,z);parent.add(leaf);if(i%3===0){addCylinder(parent,'Lotus stem',.018,.022,.42,[x,.63,z],level3Mats.lotusStem,[0,0,0],8);addSphere(parent,'Lotus flower core',[.11,.075,.11],[x,.88,z],level3Mats.lotusGold,16);for(let k=0;k<7;k++){const a=k*Math.PI*2/7;const petal=addSphere(parent,'Pink lotus petal',[.075,.18,.07],[x+Math.cos(a)*.10,.91,z+Math.sin(a)*.10],level3Mats.lotusPink,12);petal.rotation.z=Math.cos(a)*.38;petal.rotation.x=Math.sin(a)*.38;}}});
}

function level3BuildTree(parent,x,z,scale=1){
 const g=new THREE.Group();g.position.set(x,0,z);g.scale.setScalar(scale);parent.add(g);
 addCylinder(g,'Pine trunk',.18,.30,2.75,[0,1.37,0],level3Mats.bark,[0,0,0],20);
 addCylinder(g,'Pine trunk root flare',.31,.20,.42,[0,.20,0],level3Mats.bark,[0,0,0],16);
 for(let i=0;i<5;i++){
  const y=1.28+i*.48,r=1.18-i*.17;
  const foliage=i%2?level3Mats.pine:level3Mats.pineLight;
  const crown=new THREE.Mesh(new THREE.ConeGeometry(r,1.30,12,3),foliage);
  crown.position.set(0,y+.48,0);crown.castShadow=true;crown.receiveShadow=true;g.add(crown);
  // Rounded needle clusters break the simple cone silhouette into layered boughs.
  for(let k=0;k<6;k++){
   const a=k*Math.PI/3+(i%2)*.24,rr=r*.60;
   const tuft=addSphere(g,'Layered pine needle bough',[r*.43,.18,r*.31],[Math.cos(a)*rr,y+.28+Math.sin(a*2)*.045,Math.sin(a)*rr],foliage,14);
   tuft.rotation.y=-a;tuft.rotation.z=Math.cos(a)*.10;
  }
 }
}
function level3BuildLantern(parent,x,z){
 addBox(parent,'Palace lantern carved stone foot',[.65,.28,.65],[x,.14,z],level3Mats.stoneLight);
 addCylinder(parent,'Palace lantern red lacquer post',.075,.105,2.25,[x,1.38,z],level3Mats.lacquer,[0,0,0],16);
 const body=new THREE.Mesh(new THREE.CylinderGeometry(.30,.36,.62,8,1,false),level3Mats.lanternGlow);
 body.name='Traditional octagonal red palace lantern';body.position.set(x,2.72,z);body.castShadow=true;body.receiveShadow=true;parent.add(body);
 for(const y of [2.40,3.04])addCylinder(parent,'Lantern gilded octagonal band',.37,.37,.055,[x,y,z],level3Mats.gold,[0,0,0],8);
 for(let a=0;a<8;a++){
  const t=a*Math.PI/4,bar=addBox(parent,'Lantern gold lattice rib',[.035,.58,.035],[x+Math.sin(t)*.34,2.72,z+Math.cos(t)*.34],level3Mats.gold);
  bar.rotation.y=t;
 }
 addBox(parent,'Lantern upper collar',[.82,.12,.82],[x,3.14,z],level3Mats.greenBeam);
 level3AddRoof(parent,'Lantern miniature yellow glazed cap',x,z,1.12,1.12,3.20,3.52,.34);
 addCylinder(parent,'Lantern gold crown finial',.055,.09,.20,[x,3.64,z],level3Mats.gold,[0,0,0],12);
 addCylinder(parent,'Lantern hanging tassel cord',.025,.025,.26,[x,2.18,z],level3Mats.gold,[0,0,0],10);
 const tassel=addSphere(parent,'Lantern red tassel',[.07,.16,.07],[x,2.02,z],level3Mats.banner,12);
}
function level3BuildPavilion(parent,cx=11.2,cz=-10.7){
 addBox(parent,'Pond pavilion stone pad',[4.5,.30,4.0],[cx,.18,cz],level3Mats.stoneLight);
 for(const x of [-1.55,1.55])for(const z of [-1.25,1.25])level3AddPillar(parent,'Pond pavilion column',cx+x,cz+z,.34,2.35,.14);
 addBox(parent,'Pavilion upper beam',[4.0,.22,.22],[cx,2.78,cz-1.25],level3Mats.greenBeam);
 addBox(parent,'Pavilion lower beam',[4.0,.22,.22],[cx,2.78,cz+1.25],level3Mats.greenBeam);
 level3AddRoof(parent,'Lotus pond pavilion roof',cx,cz,5.2,4.7,3.15,4.85,3.1);
}

function level3BuildCourtyardWalls(parent){
 const y=.95,halfX=20.7,halfZ=19.6;
 addBox(parent,'West courtyard wall',[.58,1.9,38.7],[-halfX,y,0],level3Mats.wall);
 addBox(parent,'East courtyard wall',[.58,1.9,38.7],[halfX,y,0],level3Mats.wall);
 addBox(parent,'North courtyard wall',[40.9,1.9,.58],[0,y,-halfZ],level3Mats.wall);
 addBox(parent,'South courtyard wall west',[14.55,1.9,.58],[-13.175,y,halfZ],level3Mats.wall);
 addBox(parent,'South courtyard wall east',[14.55,1.9,.58],[13.175,y,halfZ],level3Mats.wall);
 for(let i=0;i<15;i++){
  const x=-18.9+i*2.7;
  addBox(parent,'North wall coping stone',[1.9,.16,.82],[x,1.99,-halfZ],level3Mats.stoneLight);
 }
 // Repeated red pilasters and pale stone caps make the enlarged perimeter feel intentional.
 for(const side of [-1,1])for(let i=0;i<9;i++){
  const z=-16.4+i*4.1;
  addBox(parent,'Courtyard side wall red pilaster',[.22,2.05,.30],[side*(halfX-.10),1.02,z],level3Mats.redDark);
  addBox(parent,'Courtyard side wall stone cap',[.78,.13,.72],[side*halfX,2.00,z],level3Mats.stoneLight);
 }
}
function level3FabricMaterial(color,roughness=.72){
 return new THREE.MeshPhysicalMaterial({color,bumpMap:level3Mats?.fabricRelief,bumpScale:.006,roughness,metalness:0,sheen:.26,sheenColor:new THREE.Color('#e7ddc5'),sheenRoughness:.68,side:THREE.DoubleSide});
}
function level3AddOfficial(onlyBlueOfficialForLevel2=false){
 const makePerson=(name,x,z,scale,robeHex,isEmperor=false)=>{
  const person=new THREE.Group();person.name=name;
  const robe=level3FabricMaterial(isEmperor?'#d0a13a':robeHex,.68);
  const robeDark=level3FabricMaterial(isEmperor?'#8d6828':'#263d3c',.78);
  const skin=physical('#c99f7c',.70),hair=mat('#191918',.92),trim=mat(isEmperor?'#d8b76d':'#a68a5d',.46,.42);
  addSphere(person,'Ceremonial robe body',[isEmperor?.41:.38,.66,isEmperor?.33:.30],[0,1.00,0],robe,36);
  addSphere(person,'Long robe skirt',[isEmperor?.52:.48,.54,isEmperor?.39:.36],[0,.48,0],robeDark,36);
  addBox(person,'Gilded robe front panel',[.30,.84,.045],[0,.88,.34],isEmperor?robe:trim);
  addSphere(person,'Robe shoulder left',[.24,.21,.24],[-.29,1.43,0],robe,24);addSphere(person,'Robe shoulder right',[.24,.21,.24],[.29,1.43,0],robe,24);
  const sleeveL=addSphere(person,'Ceremonial sleeve left',[.19,.43,.20],[-.45,1.10,.03],robe,24);sleeveL.rotation.z=-.35;
  const sleeveR=addSphere(person,'Ceremonial sleeve right',[.19,.43,.20],[.45,1.10,.03],robe,24);sleeveR.rotation.z=.35;
  addSphere(person,'Left hand',[.075,.11,.07],[-.49,.78,.11],skin,18);addSphere(person,'Right hand',[.075,.11,.07],[.49,.78,.11],skin,18);
  addSphere(person,'Face',[.205,.25,.20],[0,1.78,.015],skin,40);
  addSphere(person,'Hair cap',[.21,.10,.21],[0,1.96,-.01],hair,32);
  for(const sx of [-1,1]){
   addSphere(person,'Face eye',[.026,.025,.018],[sx*.073,1.80,.198],hair,14);
   level3Rod(person,'Fine embroidered robe seam',[sx*.12,.62,.34],[sx*.16,1.48,.27],.010,trim);
  }
  if(isEmperor){
   // Ming imperial changfu: round collar, four dragon roundels and a jade belt.
   const collar=new THREE.Mesh(new THREE.TorusGeometry(.205,.034,10,40),level3Mats.red);collar.rotation.x=Math.PI/2;collar.position.set(0,1.60,0);person.add(collar);
   const beltMat=physical('#3e806f',.32,{metalness:.04,clearcoat:.32,clearcoatRoughness:.28});
   const belt=new THREE.Mesh(new THREE.TorusGeometry(.345,.048,10,44),beltMat);belt.rotation.x=Math.PI/2;belt.position.set(0,1.00,0);belt.scale.set(1.12,.91,1);person.add(belt);
   const addDragonRoundel=(label,x,y,z,rotationY,radius)=>{
    const patch=new THREE.Group();patch.name='Four imperial dragon roundels · '+label;patch.position.set(x,y,z);patch.rotation.y=rotationY;person.add(patch);
    const ring=new THREE.Mesh(new THREE.TorusGeometry(radius,.017,8,32),trim);ring.position.z=.012;patch.add(ring);
    const dragon=level3CurveRod(patch,'Ming imperial dragon roundel embroidery '+label,[
     [-radius*.48,-radius*.24,.026],[-radius*.68,radius*.30,.026],[-radius*.08,radius*.55,.026],
     [radius*.45,radius*.24,.026],[radius*.22,-radius*.28,.026],[-radius*.28,-radius*.12,.026],[radius*.40,radius*.36,.026]
    ],.012,level3Mats.gold,20);
    dragon.name='Gilt coiling dragon embroidery';
    addSphere(patch,'Dragon head embroidery '+label,[.035,.030,.018],[radius*.42,radius*.34,.034],level3Mats.gold,12);
   };
   addDragonRoundel('front chest',0,1.43,.365,0,.142);
   addDragonRoundel('back chest',0,1.43,-.365,Math.PI,.142);
   addDragonRoundel('left shoulder',-.37,1.43,0,-Math.PI/2,.092);
   addDragonRoundel('right shoulder',.37,1.43,0,Math.PI/2,.092);
   // A black gauze Yishan Guan with two upturned wings replaces the generic block crown.
   addCylinder(person,'Black gauze Yishan Guan lower rim',.235,.245,.105,[0,2.035,0],hair,[0,0,0],32);
   addSphere(person,'Black gauze Yishan Guan crown',[.225,.155,.205],[0,2.145,-.015],hair,28);
   addBox(person,'Yishan Guan front band',[.31,.065,.035],[0,2.105,.187],level3Mats.dark);
   for(const sx of [-1,1]){
    const wing=addBox(person,'Upturned Yishan Guan wing '+sx,[.075,.40,.055],[sx*.285,2.315,-.045],hair,{rotation:[0,0,-sx*.24]});
    wing.castShadow=true;
    level3CurveRod(person,'Yishan Guan subtle gilt wing piping '+sx,[[sx*.25,2.16,-.075],[sx*.31,2.30,-.075],[sx*.34,2.48,-.075]],.009,trim,14);
   }
   addSphere(person,'Yishan Guan forehead gold detail',[.045,.045,.027],[0,2.19,.205],trim,16);
   const hem=new THREE.Mesh(new THREE.TorusGeometry(.455,.026,8,40),trim);hem.rotation.x=Math.PI/2;hem.position.set(0,.205,0);hem.scale.set(1.10,.90,1);hem.castShadow=true;person.add(hem);
   addBox(person,'Imperial jade belt front plaque',[.16,.095,.045],[0,1.00,.355],level3Mats.gold);
   addBox(person,'Imperial jade belt rear plaque',[.16,.095,.045],[0,1.00,-.355],level3Mats.gold);
  }else{
   // Refined Ming civil-official attire: broad-sleeved round-collar robe,
   // horizontal-wing gauze hat, rank badge, formal belt and embroidered trim.
   const officialCollar=new THREE.Mesh(new THREE.TorusGeometry(.195,.031,10,40),level3Mats.redDark);
   officialCollar.rotation.x=Math.PI/2;officialCollar.position.set(0,1.59,.015);person.add(officialCollar);
   level3CurveRod(person,'Crossed inner collar left',[[-.17,1.62,.235],[-.08,1.53,.315],[0,1.47,.34]],.018,level3Mats.stoneLight,14);
   level3CurveRod(person,'Crossed inner collar right',[[.17,1.62,.235],[.08,1.53,.315],[0,1.47,.34]],.018,level3Mats.stoneLight,14);
   level3Rod(person,'Official robe crossing sash',[-.18,1.47,.285],[.18,.84,.355],.026,trim);
   level3Rod(person,'Official robe front placket',[0,1.47,.355],[0,.57,.405],.012,trim);
   // Long, generous sleeves with contrasting cuffs and fine edge piping.
   for(const sx of [-1,1]){
    const cuff=addSphere(person,'Wide official sleeve cuff '+sx,[.215,.105,.205],[sx*.49,.80,.10],robeDark,20);
    cuff.rotation.z=-sx*.30;
    level3CurveRod(person,'Sleeve cuff embroidered edge '+sx,[
     [sx*.34,.91,.235],[sx*.48,.94,.255],[sx*.62,.88,.22],[sx*.66,.78,.18]
    ],.012,trim,16);
    level3CurveRod(person,'Sleeve seam embroidery '+sx,[
     [sx*.34,1.42,.18],[sx*.46,1.28,.20],[sx*.56,1.08,.20]
    ],.009,trim,14);
   }
   // A square buzi badge with a stylized bird motif; the bird is decorative,
   // not a claim that every attendant held the same civil rank.
   const badgeFront=new THREE.Group();badgeFront.name='Ming civil official bird rank badge, front';
   badgeFront.position.set(0,1.285,.374);person.add(badgeFront);
   addBox(badgeFront,'Rank badge dark silk ground',[.285,.30,.028],[0,0,0],level3Mats.dark);
   addBox(badgeFront,'Rank badge gilt inner field',[.247,.262,.012],[0,0,.021],level3Mats.plaque);
   const frameZ=.030;
   for(const [x,y,w,h] of [[0,.143,.27,.012],[0,-.143,.27,.012],[-.137,0,.012,.28],[.137,0,.012,.28]])
    addBox(badgeFront,'Rank badge gilt border',[w,h,.012],[x,y,frameZ],level3Mats.gold);
   level3CurveRod(badgeFront,'Embroidered bird wing',[
    [-.095,-.005,.043],[-.055,.060,.043],[.012,.078,.043],[.082,.032,.043],[.105,-.015,.043]
   ],.014,level3Mats.gold,18);
   level3CurveRod(badgeFront,'Embroidered bird body and tail',[
    [-.07,-.025,.045],[-.015,-.045,.045],[.055,-.025,.045],[.09,-.075,.045]
   ],.013,level3Mats.gold,14);
   addSphere(badgeFront,'Embroidered bird head',[.035,.031,.018],[.083,.047,.05],level3Mats.gold,12);
   level3Rod(badgeFront,'Embroidered bird beak',[.095,.052,.05],[.132,.045,.05],.006,level3Mats.gold);
   const badgeBack=badgeFront.clone(true);badgeBack.name='Ming civil official bird rank badge, back';badgeBack.position.set(0,1.285,-.374);badgeBack.rotation.y=Math.PI;person.add(badgeBack);
   // Formal belt with a jade-toned buckle and hanging pendant.
   const beltMat=physical('#345e58',.42,{metalness:.02,clearcoat:.18,clearcoatRoughness:.38});
   const waistBand=new THREE.Mesh(new THREE.TorusGeometry(.295,.043,10,40),beltMat);
   waistBand.rotation.x=Math.PI/2;waistBand.position.set(0,1.02,.005);waistBand.scale.set(1.12,.88,1);waistBand.castShadow=true;person.add(waistBand);
   addBox(person,'Official belt gilt clasp',[.145,.12,.045],[0,1.02,.342],level3Mats.gold);
   addBox(person,'Official belt jade inset',[.075,.065,.018],[0,1.02,.369],level3Mats.greenBeam);
   const pendant=addSphere(person,'Official belt jade pendant',[.07,.13,.045],[.19,.88,.30],level3Mats.greenBeam,18);pendant.rotation.z=-.18;
   const hem=new THREE.Mesh(new THREE.TorusGeometry(.405,.027,8,40),trim);
   hem.rotation.x=Math.PI/2;hem.position.set(0,.205,0);hem.scale.set(1.10,.88,1);hem.castShadow=true;person.add(hem);
   // Ming-style black gauze wushamao with long, level side wings.
   addCylinder(person,'Wushamao lower rim',.218,.226,.065,[0,1.985,0],hair,[0,0,0],32);
   addCylinder(person,'Wushamao raised crown',.178,.192,.19,[0,2.105,-.01],hair,[0,0,0],28);
   addSphere(person,'Wushamao domed crown top',[.18,.035,.19],[0,2.207,-.01],hair,24);
   addBox(person,'Wushamao front brow band',[.29,.045,.035],[0,2.04,.175],level3Mats.dark);
   for(const sx of [-1,1]){
    const wing=addBox(person,'Wushamao horizontal side wing '+sx,[.70,.045,.075],[sx*.49,2.055,-.015],hair);
    wing.rotation.z=-sx*.018;
    level3CurveRod(person,'Wushamao wing silk piping '+sx,[
     [sx*.17,2.084,-.015],[sx*.48,2.085,-.015],[sx*.80,2.072,-.015]
    ],.006,trim,12);
   }
   addSphere(person,'Official hat front knot',[.035,.035,.025],[0,2.12,.194],trim,12);
   // Subtle facial detail and formal shoes make the figures read clearly at a distance.
   for(const sx of [-1,1]){
    addSphere(person,'Official eyebrow '+sx,[.055,.014,.014],[sx*.073,1.845,.205],hair,12);
    addSphere(person,'Official moustache '+sx,[.060,.022,.022],[sx*.050,1.704,.198],hair,12);
    addBox(person,'Black official shoe '+sx,[.17,.075,.28],[sx*.13,.075,.075],hair);
   }
   addSphere(person,'Official short goatee',[.035,.060,.025],[0,1.675,.19],hair,12);
  }
  person.position.set(x,.05,z);person.scale.setScalar(scale);person.rotation.y=Math.PI;person.traverse(node=>{if(node.isMesh){node.castShadow=true;node.receiveShadow=true;}});level3Root.add(person);return person;
 };
 // Level 2 can request the exact same blue civil-official model used by Level 3.
 // Only the selected blue-robed attendant is built; its geometry, facial details,
 // rank badge, belt, sleeve trim and wushamao all come from this shared factory.
 if(onlyBlueOfficialForLevel2){
  const blueOfficial=makePerson('Ming blue-robed court official · shared Level 3 model',0,0,.78,'#263e58',false);
  blueOfficial.rotation.set(0,0,0);
  return blueOfficial;
 }
 level3Official=makePerson('Ming imperial emperor in yellow four-dragon roundel robe and black Yishan Guan',0,11.6,1.12,'#d0a13a',true);level3Emperor=level3Official;level3CourtOfficials=[];
 const officialRows=[.55,4.35,8.2];
 for(const side of [-1,1])for(let i=0;i<3;i++){const official=makePerson('Symmetrical court official '+side+' '+i,side*7.65,officialRows[i],.78,i%2?'#315d58':'#263e58',false);official.rotation.y=side<0?Math.PI+.28:Math.PI-.28;level3CourtOfficials.push(official);}
}

function level3BuildShrineTablet(parent){
 addBox(parent,'Central ancestral shrine stone dais',[4.0,.42,.75],[0,.24,-2.30],level3Mats.stoneLight);
 addBox(parent,'Ancestral shrine vermilion support',[2.8,.62,.42],[0,.73,-2.48],level3Mats.redDark);
 addBox(parent,'Ancestral spirit tablet dark lacquer frame',[2.25,1.22,.20],[0,1.60,-2.53],level3Mats.woodDark);
 addBox(parent,'Ancestral tablet gold face',[1.88,.91,.055],[0,1.63,-2.405],level3Mats.plaque);
 addBox(parent,'Tablet gold upper border',[1.95,.06,.07],[0,2.13,-2.39],level3Mats.gold);
 addBox(parent,'Tablet gold lower border',[1.95,.06,.07],[0,1.13,-2.39],level3Mats.gold);
 for(const x of [-.78,.78])addCylinder(parent,'Ancestral shrine candle stand',.055,.09,.54,[x,1.22,-1.95],level3Mats.bronzeLight,[0,0,0],16);
 for(const x of [-1.15,1.15]){addCylinder(parent,'Shrine offering vase body',.18,.23,.48,[x,.94,-1.96],level3Mats.bronzeLight,[0,0,0],20);addCylinder(parent,'Shrine vase neck',.08,.14,.18,[x,1.27,-1.96],level3Mats.bronze,[0,0,0],16);}
}
function level3CreateInteractiveItem(parent,key,label,position){
 const g=new THREE.Group();g.name=label;g.position.set(...position);g.userData.l3InteractionKey=key;g.userData.l3Home=new THREE.Vector3(...position);g.userData.l3Placed=false;parent.add(g);level3RitualItems[key]=g;return g;
}
function level3BuildRitualCenser(parent,x,y,z){
 const g=new THREE.Group();g.position.set(x,y,z);g.name='Open bronze incense censer placed at the centre of the sacrificial altar';parent.add(g);level3CenserRoot=g;
 addCylinder(g,'Censer bronze rounded body',.52,.38,.62,[0,.48,0],level3Mats.bronze,[0,0,0],48);
 addCylinder(g,'Censer flared ceremonial rim',.64,.59,.13,[0,.80,0],level3Mats.bronzeLight,[0,0,0],48);
 addCylinder(g,'Censer dark open cavity',.50,.50,.025,[0,.875,0],level3Mats.dark,[0,0,0],48);
 addCylinder(g,'Censer lower collar',.40,.42,.09,[0,.20,0],level3Mats.bronzeLight,[0,0,0],36);
 for(const side of [-1,1]){
  addSphere(g,'Censer loop handle socket',[.15,.15,.14],[side*.58,.64,0],level3Mats.bronzeLight,20);
  const handle=new THREE.Mesh(new THREE.TorusGeometry(.18,.045,12,28),level3Mats.bronzeLight);handle.position.set(side*.69,.70,0);handle.rotation.y=Math.PI/2;handle.castShadow=true;g.add(handle);
  const leg=addBox(g,'Censer tripod leg',[.16,.48,.17],[side*.29,-.01,.20],level3Mats.bronze);leg.rotation.z=side*.18;
 }
 addSphere(g,'Censer front taotie ornament',[.20,.18,.075],[0,.54,.40],level3Mats.gold,20);
 for(let i=0;i<8;i++){const a=i*Math.PI/4;addSphere(g,'Censer rim boss',[.045,.045,.045],[Math.cos(a)*.61,.87,Math.sin(a)*.61],level3Mats.gold,12);}
 level3CenserSmoke=new THREE.Group();level3CenserSmoke.name='Soft incense smoke';level3CenserSmoke.visible=false;g.add(level3CenserSmoke);
 const smokeMat=new THREE.MeshBasicMaterial({color:'#f0e6cf',transparent:true,opacity:.20,depthWrite:false});
 for(let i=0;i<9;i++){const puff=new THREE.Mesh(new THREE.SphereGeometry(.12+(i%3)*.035,14,10),smokeMat.clone());puff.scale.set(1.4,1,.9);puff.position.set(Math.sin(i*1.7)*.11,.98+i*.16,Math.cos(i*1.2)*.08);puff.material.opacity=.12+(i%3)*.025;level3CenserSmoke.add(puff);}
 return g;
}
function level3SyncIncenseDestinationToCenser(){
 const item=level3RitualItems.incense,censer=level3CenserRoot;
 if(!item||!censer)return;
 censer.updateMatrixWorld(true);
 let center=censer.getWorldPosition(new THREE.Vector3());
 let rimY=center.y+.875; // fallback for the procedural censer if its GLB has not loaded yet
 let mouthWidth=1.0,mouthDepth=.92;
 const model=censer.children.find(child=>child!==level3CenserSmoke&&child!==censer.userData?.l3AshBed);
 if(model){
  model.updateMatrixWorld(true);
  const bounds=new THREE.Box3().setFromObject(model);
  if(!bounds.isEmpty()){
   const modelCenter=bounds.getCenter(new THREE.Vector3());
   const size=bounds.getSize(new THREE.Vector3());
   center.x=modelCenter.x;center.z=modelCenter.z;rimY=bounds.max.y;
   mouthWidth=Math.max(.62,size.x*.42);
   mouthDepth=Math.max(.56,size.z*.36);
  }
 }
 let ash=censer.userData?.l3AshBed||null;
 if(!ash){
  const ashGeom=new THREE.CylinderGeometry(.52,.58,.085,40,1,false);
  const ashMat=new THREE.MeshStandardMaterial({
   color:'#414141',
   roughness:1,
   metalness:0,
   emissive:'#030303',
   emissiveIntensity:.003
  });
  ash=new THREE.Mesh(ashGeom,ashMat);
  ash.name='Censer ash bed';
  ash.castShadow=false;ash.receiveShadow=true;
  const pos=ash.geometry.attributes.position;
  for(let i=0;i<pos.count;i++){
   const y=pos.getY(i),x=pos.getX(i),z=pos.getZ(i);
   if(y>0){
    const r=Math.sqrt(x*x+z*z);
    const mound=(1-Math.min(1,r/.58))*.012;
    const ripple=Math.sin(x*18)*.004+Math.cos(z*16)*.003;
    pos.setY(i,y+mound+ripple);
   }
  }
  pos.needsUpdate=true;
  ash.geometry.computeVertexNormals();
  const ashClumps=new THREE.Group();
  ashClumps.name='Censer ash texture';
  const ashSpeckPalette=['#292929','#363636','#484848','#202020'];
  for(let i=0;i<28;i++){
   const a=i*2.399963229728653;
   const r=.05+Math.sqrt(i/28)*.36;
   const speckMat=new THREE.MeshStandardMaterial({
    color:ashSpeckPalette[i%ashSpeckPalette.length],
    roughness:1,
    metalness:0
   });
   const speck=new THREE.Mesh(new THREE.IcosahedronGeometry(.010+(i%4)*.0025,0),speckMat);
   speck.scale.set(1.45,.42,1.15);
   speck.position.set(Math.cos(a)*r,.043+((i%5)-2)*.0013,Math.sin(a)*r*.88);
   speck.rotation.set((i%5)*.22,a,(i%7)*.11);
   speck.castShadow=false;
   speck.receiveShadow=true;
   ashClumps.add(speck);
  }
  ash.add(ashClumps);
  if(!censer.userData)censer.userData={};
  censer.userData.l3AshBed=ash;
  censer.add(ash);
 }
 const ashWorld=new THREE.Vector3(center.x,rimY-.235,center.z);
 const ashLocal=ashWorld.clone();
 censer.worldToLocal(ashLocal);
 ash.position.copy(ashLocal);
 ash.scale.set(mouthWidth,.92,mouthDepth);
 ash.visible=true;
 // Sink the offering a little deeper so the three sticks feel planted in ash.
 const targetWorld=new THREE.Vector3(center.x,rimY-.27,center.z);
 if(item.parent){item.parent.updateMatrixWorld(true);item.parent.worldToLocal(targetWorld);}
 if(!item.userData.l3Destination)item.userData.l3Destination=new THREE.Vector3();
 item.userData.l3Destination.copy(targetWorld);
}
function level3ApplyIncenseBurnState(){
 if(!level3IncenseSticks)return;
 const sticks=level3IncenseSticks.children||[];
 if(!sticks.length)return;
 const placed=!!level3RitualItems.incense?.userData?.l3Placed;
 const burnScales=[1,1,1,.92,.82,.70,.58,.48];
 const scaleY=placed?(burnScales[Math.max(0,Math.min(7,level3RitualStep))]||1):1;
 sticks.forEach(stick=>{
  if(!stick)return;
  stick.scale.y=scaleY;
  // Keep the lower end anchored so the shortening feels like the incense is burning
  // from the tip downward while still remaining planted in the censer ash.
  stick.position.y=.05*(1-scaleY);
  const ember=stick.children.find(child=>/ember/i.test(child.name||''));
  if(ember)ember.visible=scaleY>.36;
 });
 if(level3CenserSmoke&&placed){
  level3CenserSmoke.visible=true;
  level3CenserSmoke.scale.setScalar(1+.26*(1-scaleY));
 }
}
function level3BuildSacrificeTable(parent){
 level3RitualItems={};const cz=3.45,topY=1.48;
 // Main altar table on the processional axis.
 addBox(parent,'Central sacrificial altar table timber base',[6.8,.22,2.65],[0,.14,cz],level3Mats.woodDark);
 for(const x of [-2.85,2.85])for(const z of [-.88,.88]){addBox(parent,'Altar table carved leg',[.34,1.14,.34],[x,.78,cz+z],level3Mats.woodDark);addBox(parent,'Altar table gilt foot',[.48,.14,.48],[x,.20,cz+z],level3Mats.gold);}
 addBox(parent,'Altar table solid timber apron',[6.25,.42,.22],[0,1.12,cz+1.15],level3Mats.woodDark);
 addBox(parent,'Altar table front gilt panel',[3.5,.26,.055],[0,1.13,cz+1.275],level3Mats.gold);
 addBox(parent,'Altar table polished top',[7.05,.25,2.85],[0,1.39,cz],level3Mats.wood);
 addBox(parent,'Altar table front wood edging',[7.05,.045,.06],[0,1.532,cz+1.39],level3Mats.woodDark);
 addBox(parent,'Altar table rear wood edging',[7.05,.045,.06],[0,1.532,cz-1.39],level3Mats.woodDark);
 addBox(parent,'Altar table left wood edging',[.06,.045,2.78],[-3.50,1.532,cz],level3Mats.woodDark);
 addBox(parent,'Altar table right wood edging',[.06,.045,2.78],[3.50,1.532,cz],level3Mats.woodDark);
 addBox(parent,'Altar table vermilion silk runner',[5.7,.035,1.15],[0,1.535,cz],level3Mats.banner);
 for(const side of [-1,1]){
  const x=side*5.35;addBox(parent,'Symmetrical offering side table timber base',[2.35,.18,2.75],[x,.14,cz],level3Mats.woodDark);
  for(const dx of [-.82,.82])for(const dz of [-.92,.92])addBox(parent,'Side offering table leg',[.20,.72,.20],[x+dx,.56,cz+dz],level3Mats.woodDark);
  addBox(parent,'Side offering table solid wood apron',[2.08,.28,.18],[x, .90,cz+1.16],level3Mats.woodDark);
  addBox(parent,'Side offering table polished top',[2.5,.18,2.9],[x,1.02,cz],level3Mats.wood);
  addBox(parent,'Side offering table front wood edging',[2.5,.035,.055],[x,1.125,cz+1.42],level3Mats.woodDark);
  addBox(parent,'Side offering table rear wood edging',[2.5,.035,.055],[x,1.125,cz-1.42],level3Mats.woodDark);
  addBox(parent,'Side offering table left wood edging',[.055,.035,2.78],[x-1.22,1.125,cz],level3Mats.woodDark);
  addBox(parent,'Side offering table right wood edging',[.055,.035,2.78],[x+1.22,1.125,cz],level3Mats.woodDark);
 }
 level3BuildRitualCenser(parent,0,1.55,cz);
 // Left stand: incense, jade bi and silk. These objects move to the central altar when chosen.
 const incense=level3CreateInteractiveItem(parent,'incense','Aromatic incense sticks',[0,1.56,cz+1.12]);
 // Three warm, toon-shaded incense sticks: sandalwood bodies, cinnabar bands,
 // fine gilt collars and dark ember tips. They remain grouped for one clean placement animation.
 level3IncenseSticks=new THREE.Group();level3IncenseSticks.name='Three colourful cartoon incense sticks';incense.add(level3IncenseSticks);
 const incenseBodyMats=[
  level3CreateToonMaterial('#8a5732'),
  level3CreateToonMaterial('#734424'),
  level3CreateToonMaterial('#9a6238')
 ];
 const incenseCharMat=level3CreateToonMaterial('#2f1f18');
 const incenseCinnabarMat=level3CreateToonMaterial('#a94332');
 const incenseGoldMat=level3CreateToonMaterial('#e2b75d');
 const incenseEmberMat=new THREE.MeshBasicMaterial({color:'#ff8a2b'});
 [-.11,0,.11].forEach((x,index)=>{
  const stick=new THREE.Group();stick.name='Incense stick '+(index+1);stick.position.x=x;level3IncenseSticks.add(stick);
  addCylinder(stick,'Warm sandalwood incense shaft '+(index+1),.020,.028,.78,[0,.44,0],incenseBodyMats[index],[0,0,0],16);
  addCylinder(stick,'Charred incense tip '+(index+1),.016,.021,.09,[0,.84,0],incenseCharMat,[0,0,0],14);
  addCylinder(stick,'Cinnabar binding band '+(index+1),.030,.030,.026,[0,.14,0],incenseCinnabarMat,[0,0,0],16);
  addCylinder(stick,'Fine gold binding ring '+(index+1),.030,.030,.012,[0,.17,0],incenseGoldMat,[0,0,0],16);
  addSphere(stick,'Glowing ember at incense tip '+(index+1),[.018,.014,.018],[0,.905,0],incenseEmberMat,12);
 });
 // The small wooden holder is visible while the incense waits on the side table.
 // It disappears after the sticks are transferred into the censer.
 level3IncenseHolder=new THREE.Group();level3IncenseHolder.name='Incense holder base';incense.add(level3IncenseHolder);
 addBox(level3IncenseHolder,'Dark warm-wood incense holder', [.48,.07,.25],[0,.06,0],level3CreateToonMaterial('#80502f'));
 addBox(level3IncenseHolder,'Incense holder gilt front inlay',[.30,.012,.018],[0,.098,.126],level3CreateToonMaterial('#d8ad58'));
 const jade=level3CreateInteractiveItem(parent,'jade','Jade bi disc',[-5.72,1.22,cz+.48]);
 const jadeMat=physical('#789b87',.27,{metalness:0,clearcoat:.22,clearcoatRoughness:.38,envMapIntensity:.78});
 const jadeRing=new THREE.Mesh(new THREE.TorusGeometry(.34,.075,16,48),jadeMat);jadeRing.rotation.x=Math.PI/2;jadeRing.position.y=.12;jadeRing.castShadow=true;jade.add(jadeRing);
 const jadeInner=new THREE.Mesh(new THREE.CylinderGeometry(.13,.13,.025,32),level3Mats.dark);jadeInner.rotation.x=Math.PI/2;jadeInner.position.set(0,.12,0);jade.add(jadeInner);
 const silk=level3CreateInteractiveItem(parent,'silk','Folded blue-green silk',[-4.88,1.22,cz+.50]);
 addBox(silk,'Silk offering bolt',[.72,.24,.30],[0,.15,0],level3Mats.silk);
 addBox(silk,'Silk gold tie',[.12,.27,.32],[0,.16,0],level3Mats.gold);
 // Right stand: symbolic meat, grain and the three ritual wine cups.
 const meat=level3CreateInteractiveItem(parent,'meat','Bronze tray with sacrificial meat',[5.72,1.20,cz-.37]);
 addCylinder(meat,'Meat offering bronze platter',.42,.48,.10,[0,.06,0],level3Mats.bronzeLight,[0,0,0],32);
 addSphere(meat,'Symbolic meat offering',[.30,.17,.24],[0,.20,0],mat('#8d4936',.72),24);
 addSphere(meat,'Meat offering garnish',[.17,.10,.14],[.10,.32,.04],mat('#a46c3e',.7),18);
 const grain=level3CreateInteractiveItem(parent,'grain','Grain offering bowl',[4.88,1.20,cz-.35]);
 addCylinder(grain,'Grain offering bronze bowl',.34,.27,.24,[0,.12,0],level3Mats.bronzeLight,[0,0,0],32);
 const grainMat=mat('#d4b45f',.85);for(let i=0;i<13;i++){const a=i*2.399,r=.08+(i%4)*.045;addSphere(grain,'Golden grain kernels',[.055,.045,.07],[Math.cos(a)*r,.27+((i%3)*.018),Math.sin(a)*r],grainMat,10);}
 const cupPositions=[[4.65,cz+.85],[5.35,cz+.85],[6.05,cz+.85]];
 cupPositions.forEach((p,i)=>{const cup=level3CreateInteractiveItem(parent,'cup'+(i+1),'Ritual wine cup '+(i+1),[p[0],1.20,p[1]]);addCylinder(cup,'Bronze ritual wine cup',.14,.10,.27,[0,.17,0],level3Mats.bronzeLight,[0,0,0],24);addCylinder(cup,'Wine surface',.115,.115,.018,[0,.31,0],mat('#7f2928',.22,.15),[0,0,0],24);addCylinder(cup,'Wine cup stem',.045,.055,.12,[0,.03,0],level3Mats.bronze,[0,0,0],18);});
 // Final positions are placed on the main altar table, symmetrically around the censer.
 const destinations={incense:[0,2.275,cz],jade:[-2.65,1.59,cz-.25],silk:[-1.85,1.59,cz+.55],meat:[2.65,1.59,cz-.75],grain:[1.85,1.59,cz+.05],cup1:[-.82,1.515,cz+1.00],cup2:[0,1.515,cz+1.00],cup3:[.82,1.515,cz+1.00]};
 Object.entries(destinations).forEach(([key,pos])=>{if(level3RitualItems[key])level3RitualItems[key].userData.l3Destination=new THREE.Vector3(...pos);});
 // Symmetrical ceremonial music instruments flank the altar approach.
 for(const side of [-1,1]){const x=side*4.55;addCylinder(parent,'Ritual drum red body',.48,.48,.72,[x,.87,-.25],level3Mats.redDark,[Math.PI/2,0,0],28);addCylinder(parent,'Ritual drum pale hide',.49,.49,.035,[x,.87,-.64],physical('#dfcfaa',.88),[Math.PI/2,0,0],28);addBox(parent,'Ceremonial drum stand',[.20,.70,.75],[x,.38,-.25],level3Mats.woodDark);addCylinder(parent,'Bronze ritual bell',.23,.36,.55,[side*7.05,.90,-.25],level3Mats.bronzeLight,[0,0,0],24);addCylinder(parent,'Bell crown',.10,.14,.16,[side*7.05,1.24,-.25],level3Mats.gold,[0,0,0],16);}
 // A small prayer scroll waits at the front of the central altar; it is burned in Stage 7.
 level3PrayerScroll=new THREE.Group();level3PrayerScroll.name='Prayer scroll for the sending-off rite';level3PrayerScroll.position.set(0,1.10,6.0);
 addCylinder(level3PrayerScroll,'Prayer scroll rolled bamboo core',.07,.07,.72,[0,0,0],level3Mats.woodDark,[0,0,Math.PI/2],20);addBox(level3PrayerScroll,'Prayer scroll ivory paper',[.66,.035,.33],[0,.03,0],mat('#e2d3b3',.88));addBox(level3PrayerScroll,'Prayer scroll red seal',[.10,.018,.10],[.22,.055,.08],level3Mats.red);parent.add(level3PrayerScroll);
 // Small folded gold-paper offerings are prepared beside the written prayer for the sending-off fire.
 level3PaperOfferings=new THREE.Group();level3PaperOfferings.name='Designated folded paper offerings';level3PaperOfferings.position.set(0,1.10,6.0);parent.add(level3PaperOfferings);
 for(let i=0;i<3;i++){
  const paper=new THREE.Group();paper.position.set((i-1)*.28,.02,-.16+(i%2)*.12);paper.rotation.y=(i-1)*.18;level3PaperOfferings.add(paper);
  addBox(paper,'Folded gold ritual paper base',[.22,.035,.16],[0,0,0],level3Mats.paperGold);
  addBox(paper,'Folded gold ritual paper ridge',[.22,.06,.045],[0,.04,0],level3Mats.paperGold);
 }
 // A small ceremonial brazier is positioned on the central axis in front of the altar.
 const brazier=new THREE.Group();brazier.name='Prayer burning brazier';brazier.position.set(0,0,6.0);parent.add(brazier);
 addBox(brazier,'Brazier stone foot',[1.5,.25,1.2],[0,.13,0],level3Mats.stoneLight);addCylinder(brazier,'Bronze prayer brazier body',.52,.42,.60,[0,.62,0],level3Mats.bronze,[0,0,0],32);addCylinder(brazier,'Bronze brazier rim',.62,.55,.12,[0,.98,0],level3Mats.bronzeLight,[0,0,0],32);
 level3PrayerFlame=new THREE.Group();level3PrayerFlame.name='Ceremonial prayer flame';level3PrayerFlame.visible=false;brazier.add(level3PrayerFlame);
 for(let i=0;i<5;i++){const flame=new THREE.Mesh(new THREE.ConeGeometry(.13+(i%2)*.04,.58+(i%3)*.1,10),new THREE.MeshBasicMaterial({color:i%2?'#ed8c3c':'#f2c66d',transparent:true,opacity:.83,depthWrite:false}));flame.position.set((i-2)*.13,1.34+(i%2)*.07,0);level3PrayerFlame.add(flame);}
}
let level3ToonGradient=null;
function level3GetToonGradient(){
 if(level3ToonGradient)return level3ToonGradient;
 const data=new Uint8Array([
  58,58,58,255,
  112,112,112,255,
  184,184,184,255,
  248,248,248,255
 ]);
 level3ToonGradient=new THREE.DataTexture(data,4,1,THREE.RGBAFormat);
 level3ToonGradient.magFilter=THREE.NearestFilter;
 level3ToonGradient.minFilter=THREE.NearestFilter;
 level3ToonGradient.generateMipmaps=false;
 level3ToonGradient.needsUpdate=true;
 return level3ToonGradient;
}
function level3CreateToonMaterial(color){
 return new THREE.MeshToonMaterial({color,gradientMap:level3GetToonGradient(),side:THREE.DoubleSide});
}
function level3ApplyCartoonStyle(root,kind,tintStrength=.34){
 if(!root)return;
 const palettes={
  jade:'#a4d8a9',silk:'#73bcb2',meat:'#e18c70',grain:'#e6bd68',
  cup:'#dca56d',censer:'#d09a56'
 };
 const tint=new THREE.Color(palettes[kind]||'#d8b47a');
 const gradientMap=level3GetToonGradient();
 // Keep shared materials shared: the palace contains many repeated architectural pieces.
 const converted=new Map();
 const convert=original=>{
  if(!original)return original;
  if(converted.has(original))return converted.get(original);
  // Leave deliberately unlit utility/glow materials alone; convert all lit materials
  // (standard, physical, phong, lambert and existing toon) to the same stepped shading.
  if(original.isMeshBasicMaterial||original.isShaderMaterial||original.isRawShaderMaterial){converted.set(original,original);return original;}
  const base=original.color?original.color.clone():new THREE.Color('#ffffff');
  if(tintStrength>0)base.lerp(tint,tintStrength);
  const toon=new THREE.MeshToonMaterial({
   color:base,
   map:original.map||null,
   alphaMap:original.alphaMap||null,
   aoMap:original.aoMap||null,
   aoMapIntensity:Number.isFinite(original.aoMapIntensity)?original.aoMapIntensity:1,
   lightMap:original.lightMap||null,
   lightMapIntensity:Number.isFinite(original.lightMapIntensity)?original.lightMapIntensity:1,
   bumpMap:original.bumpMap||null,
   bumpScale:Number.isFinite(original.bumpScale)?original.bumpScale*.62:1,
   normalMap:original.normalMap||null,
   normalMapType:original.normalMapType,
   normalScale:original.normalScale?.clone?original.normalScale.clone():new THREE.Vector2(1,1),
   displacementMap:original.displacementMap||null,
   displacementScale:Number.isFinite(original.displacementScale)?original.displacementScale:1,
   displacementBias:Number.isFinite(original.displacementBias)?original.displacementBias:0,
   emissive:original.emissive?original.emissive.clone():new THREE.Color(0x000000),
   emissiveMap:original.emissiveMap||null,
   emissiveIntensity:Number.isFinite(original.emissiveIntensity)?Math.min(original.emissiveIntensity,.42):1,
   gradientMap,
   vertexColors:!!original.vertexColors,
   flatShading:!!original.flatShading,
   transparent:!!original.transparent,
   opacity:Number.isFinite(original.opacity)?original.opacity:1,
   alphaTest:Number.isFinite(original.alphaTest)?original.alphaTest:0,
   side:Number.isFinite(original.side)?original.side:THREE.FrontSide,
   depthWrite:original.depthWrite!==false,
   depthTest:original.depthTest!==false,
   fog:original.fog!==false,
   toneMapped:original.toneMapped!==false,
   wireframe:!!original.wireframe
  });
  toon.name=(original.name||kind)+' · unified cartoon toon';
  toon.needsUpdate=true;
  converted.set(original,toon);
  return toon;
 };
 root.traverse(node=>{
  if(!node.isMesh)return;
  node.material=Array.isArray(node.material)?node.material.map(convert):convert(node.material);
  node.castShadow=true;
  node.receiveShadow=true;
 });
}

function level3PrepareImportedOfferingModel(sceneRoot,rotationX,targetHorizontalWidth,label){
 const oriented=new THREE.Group();oriented.name=label+' · imported GLB';oriented.add(sceneRoot);
 oriented.rotation.x=rotationX;oriented.updateMatrixWorld(true);
 const bounds=new THREE.Box3().setFromObject(oriented);
 const size=bounds.getSize(new THREE.Vector3()),center=bounds.getCenter(new THREE.Vector3());
 const horizontal=Math.max(size.x,size.z);
 if(!Number.isFinite(horizontal)||horizontal<1e-6)throw new Error(label+' model has invalid dimensions');
 // Keep the model's authored materials and textures; only centre its footprint, sit its base on y=0 and fit its scale.
 oriented.position.set(-center.x,-bounds.min.y,-center.z);
 oriented.scale.setScalar(targetHorizontalWidth/horizontal);
 oriented.updateMatrixWorld(true);
 const styleKind=/jade/i.test(label)?'jade':/silk/i.test(label)?'silk':/meat/i.test(label)?'meat':/grain/i.test(label)?'grain':'cup';
 level3ApplyCartoonStyle(oriented,styleKind);
 oriented.traverse(node=>{if(node.isMesh){node.castShadow=true;node.receiveShadow=true;}});
 return oriented;
}
function level3ReplaceOfferingModel(item,template,label){
 if(!item||!template)return false;
 // Remove only the old procedural offering meshes. Shared scene materials are not disposed.
 item.children.slice().forEach(child=>{
  child.traverse?.(node=>{if(node.isMesh&&node.geometry)node.geometry.dispose();});
  item.remove(child);
 });
 const clone=template.clone(true);clone.name=label+' · supplied model';
 clone.traverse(node=>{if(node.isMesh){node.castShadow=true;node.receiveShadow=true;}});
 item.add(clone);return true;
}
function level3PrepareImportedCenserModel(sceneRoot,targetHorizontalWidth,label){
 // Honour the model's authored GLB orientation, centre its footprint and sit its base on the altar.
 sceneRoot.updateMatrixWorld(true);
 const bounds=new THREE.Box3().setFromObject(sceneRoot);
 const size=bounds.getSize(new THREE.Vector3()),center=bounds.getCenter(new THREE.Vector3());
 const horizontal=Math.max(size.x,size.z);
 if(!Number.isFinite(horizontal)||horizontal<1e-6)throw new Error(label+' model has invalid dimensions');
 const wrapper=new THREE.Group();wrapper.name=label+' · supplied GLB';
 const placement=new THREE.Group();placement.position.set(-center.x,-bounds.min.y,-center.z);placement.add(sceneRoot);wrapper.add(placement);
 wrapper.scale.setScalar(targetHorizontalWidth/horizontal);
 wrapper.traverse(node=>{
  if(!node.isMesh)return;
  node.castShadow=true;node.receiveShadow=true;
  const materials=Array.isArray(node.material)?node.material:[node.material];
  materials.forEach(material=>{if(material){material.side=THREE.DoubleSide;if(Number.isFinite(material.envMapIntensity))material.envMapIntensity=Math.min(material.envMapIntensity,.52);material.needsUpdate=true;}});
 });
 level3ApplyCartoonStyle(wrapper,'censer');
 return wrapper;
}
function level3ReplaceCenserModel(root,template,label){
 if(!root||!template)return false;
 // Retain the live smoke group, but remove the hand-built bronze body and handles.
 root.children.slice().forEach(child=>{
  if(child===level3CenserSmoke)return;
  child.traverse?.(node=>{if(node.isMesh&&node.geometry)node.geometry.dispose();});
  root.remove(child);
 });
 const clone=template.clone(true);clone.name=label+' · supplied model';
 clone.traverse(node=>{if(node.isMesh){node.castShadow=true;node.receiveShadow=true;}});
 root.add(clone);
 return true;
}
async function level3LoadOfferingModels(){
 if(window.__suisuiLevel3OfferingLoadPromise)return window.__suisuiLevel3OfferingLoadPromise;
 const task=(async()=>{
  if(!loader)throw new Error('The GLB model loader is unavailable');
  const specs=[
   {asset:'jade',key:'jade',label:'Jade bi',rotationX:0,targetWidth:.59},
   {asset:'silk',key:'silk',label:'Bundled silk',rotationX:0,targetWidth:.96},
   {asset:'meat',key:'meat',label:'Sacrificial meat',rotationX:0,targetWidth:.84},
   {asset:'grain',key:'grain',label:'Grain offering',rotationX:0,targetWidth:.78},
   {asset:'cup',key:'cup1',label:'Ritual wine cup',rotationX:0,targetWidth:.43}
  ];
  const templates={};
  for(let i=0;i<specs.length;i++){
   const spec=specs[i],encoded=LEVEL3_OFFERING_GLB_GZIP_BASE64[spec.asset];
   if(!encoded)throw new Error('Missing supplied Level 3 model asset: '+spec.asset);
   const status=$('level3SceneStatus');if(status)status.textContent='Loading supplied ritual models · '+(i+1)+' / '+specs.length+' · '+spec.label;
   const binary=await decodeBundledGzipBase64(encoded,'Level 3 '+spec.label);
   const gltf=await new Promise((resolve,reject)=>{
    try{loader.parse(binary,'',resolve,reject);}catch(error){reject(error);}
   });
   if(!gltf||!gltf.scene)throw new Error('The supplied '+spec.label+' GLB does not contain a scene');
   templates[spec.asset]=level3PrepareImportedOfferingModel(gltf.scene,spec.rotationX,spec.targetWidth,spec.label);
   // Yield between compressed Draco GLB parses so the browser can keep the scene responsive.
   await new Promise(resolve=>requestAnimationFrame(()=>resolve()));
  }
  level3ReplaceOfferingModel(level3RitualItems.jade,templates.jade,'Jade bi');
  level3ReplaceOfferingModel(level3RitualItems.silk,templates.silk,'Silk bundle');
  level3ReplaceOfferingModel(level3RitualItems.meat,templates.meat,'Sacrificial meat');
  level3ReplaceOfferingModel(level3RitualItems.grain,templates.grain,'Sacrificial grain');
  // Parse the wine cup GLB once, then make three independent scene clones for the three ritual stages.
  ['cup1','cup2','cup3'].forEach((key,index)=>level3ReplaceOfferingModel(level3RitualItems[key],templates.cup,'Ritual wine cup '+(index+1)));
  const censerEncoded=LEVEL3_OFFERING_GLB_GZIP_BASE64.censer;
  if(!censerEncoded)throw new Error('Missing supplied Level 3 central incense censer model');
  const censerStatus=$('level3SceneStatus');if(censerStatus)censerStatus.textContent='Loading supplied central incense censer…';
  const censerBinary=await decodeBundledGzipBase64(censerEncoded,'Level 3 central incense censer');
  const censerGLTF=await new Promise((resolve,reject)=>{try{loader.parse(censerBinary,'',resolve,reject);}catch(error){reject(error);}});
  if(!censerGLTF||!censerGLTF.scene)throw new Error('The supplied central incense censer GLB does not contain a scene');
  templates.censer=level3PrepareImportedCenserModel(censerGLTF.scene,1.20,'Central incense censer');
  level3ReplaceCenserModel(level3CenserRoot,templates.censer,'Central incense censer');
   level3SyncIncenseDestinationToCenser();
  if(level3Renderer){level3Renderer.shadowMap.needsUpdate=true;}
  // Build the finale's transparent material variants after the GLBs load, rather than
  // at the exact moment the final animation starts. This removes its first-frame hitch.
  level3PrepareFinalShowcaseFade();
  if($('level3SceneStatus'))$('level3SceneStatus').textContent='Supplied cartoon-shaded ritual models loaded · three incense sticks · three cloned wine cups · ritual interactions retained';
  level3RequestRender();
  if($('level3SceneOverlay')?.classList.contains('show'))level3CaptureCover();
  return true;
 })().catch(error=>{
  console.error('Level 3 supplied offering models could not be loaded:',error);
  if($('level3SceneStatus'))$('level3SceneStatus').textContent='Supplied offering models could not be loaded. Check model/CDN access and reload.';
  return false;
 });
 window.__suisuiLevel3OfferingLoadPromise=task;
 return task;
}
function level3BuildOriginalCourtyard(){
 level3Root=new THREE.Group();level3Root.name='Original Three.js Imperial Palace and Garden';level3Scene.add(level3Root);
 // Reuse the same tactile wood, woven-fibre and aged-metal surface language as Levels 1–2.
 // All maps are generated locally; the courtyard has no external texture dependencies.
 const l3StoneMap=makeNoiseTexture('#a59d8c',['#d4c8b2','#8b887e','#b8ad98','#777a72','#e0d3bb']);
 l3StoneMap.repeat.set(5.0,4.6);l3StoneMap.encoding=THREE.sRGBEncoding;l3StoneMap.needsUpdate=true;
 const l3PlasterMap=makeNoiseTexture('#a56d57',['#c68b70','#874f40','#b87860','#d09a7b']);
 l3PlasterMap.repeat.set(2.6,2.0);l3PlasterMap.encoding=THREE.sRGBEncoding;l3PlasterMap.needsUpdate=true;
 const l3WoodMap=makeWoodGrainTexture();l3WoodMap.repeat.set(1.25,.9);l3WoodMap.encoding=THREE.sRGBEncoding;l3WoodMap.needsUpdate=true;
 const l3WoodRelief=makeRitualWoodRelief();l3WoodRelief.repeat.set(1.15,.85);
 const l3MetalMap=makeScratchedMetalTexture();l3MetalMap.encoding=THREE.sRGBEncoding;l3MetalMap.needsUpdate=true;
 const l3MetalRelief=makeRitualMetalRelief();
 const l3FabricMap=makeWovenTexture();l3FabricMap.encoding=THREE.sRGBEncoding;l3FabricMap.needsUpdate=true;
 const l3FabricRelief=makeRitualFabricRelief();
 const l3CeramicRelief=makeRitualCeramicRelief();
 const l3BronzePatinaMap=makeNoiseTexture('#756b53',['#4f5b49','#9c8962','#62694c','#b09b70','#786d50']);l3BronzePatinaMap.repeat.set(2.2,1.8);l3BronzePatinaMap.encoding=THREE.sRGBEncoding;l3BronzePatinaMap.needsUpdate=true;
 const l3PaperMap=makeNoiseTexture('#a2a2a2',['#777777','#b8b8b8','#8a8a8a','#c1c1c1']);l3PaperMap.repeat.set(1.4,1.2);l3PaperMap.encoding=THREE.sRGBEncoding;l3PaperMap.needsUpdate=true;
 const l3RoofMap=makeNoiseTexture('#c6a34e',['#e0c875','#a9843d','#bd994b','#ead58c']);l3RoofMap.repeat.set(7,5);l3RoofMap.encoding=THREE.sRGBEncoding;l3RoofMap.needsUpdate=true;
 const level3Anisotropy=Math.min(12,level3Renderer.capabilities.getMaxAnisotropy());[l3StoneMap,l3PlasterMap,l3WoodMap,l3WoodRelief,l3MetalMap,l3MetalRelief,l3FabricMap,l3FabricRelief,l3CeramicRelief,l3BronzePatinaMap,l3PaperMap,l3RoofMap].forEach(texture=>{texture.anisotropy=level3Anisotropy;texture.needsUpdate=true;});
 const stoneMat=(color,roughness=.9)=>new THREE.MeshStandardMaterial({color,map:l3StoneMap,bumpMap:l3CeramicRelief,roughnessMap:l3CeramicRelief,bumpScale:.018,roughness,envMapIntensity:.78});
 const woodMat=(color,roughness=.72)=>new THREE.MeshPhysicalMaterial({color,map:l3WoodMap,bumpMap:l3WoodRelief,roughnessMap:l3WoodRelief,bumpScale:.022,roughness:Math.max(.62,roughness),metalness:0,clearcoat:roughness<.58?.14:.05,clearcoatRoughness:.42,envMapIntensity:.52});
 const lacquerMat=(color,roughness=.44)=>new THREE.MeshPhysicalMaterial({color,map:l3WoodMap,bumpMap:l3WoodRelief,roughnessMap:l3WoodRelief,bumpScale:.009,roughness,metalness:0,clearcoat:.48,clearcoatRoughness:.28,envMapIntensity:.92});
 const bronzeMat=(roughness=.5)=>new THREE.MeshStandardMaterial({color:'#ffffff',map:l3BronzePatinaMap,bumpMap:l3MetalRelief,roughnessMap:l3MetalRelief,bumpScale:.0038,metalness:.70,roughness,envMapIntensity:1.02});
 level3Mats={
  ground:stoneMat('#c2bbaa',.97),stone:stoneMat('#aaa69a',.96),stoneLight:stoneMat('#d0c9ba',.94),
  paver:new THREE.MeshStandardMaterial({color:'#a49d8d',map:l3StoneMap,bumpMap:l3CeramicRelief,bumpScale:.036,roughness:.985,metalness:0,envMapIntensity:.26}),
  wall:new THREE.MeshStandardMaterial({color:'#a75c49',map:l3PlasterMap,bumpMap:l3CeramicRelief,roughnessMap:l3CeramicRelief,bumpScale:.018,roughness:.9,envMapIntensity:.62}),
  wood:woodMat('#c29a68',.49),woodDark:woodMat('#65452f',.72),red:lacquerMat('#a43b31',.42),redDark:lacquerMat('#6b2e29',.50),door:lacquerMat('#702b25',.38),
  greenBeam:lacquerMat('#315f52',.43),lacquer:lacquerMat('#85342c',.38),
  roof:new THREE.MeshPhysicalMaterial({color:'#c4a04d',map:l3RoofMap,bumpMap:l3CeramicRelief,roughnessMap:l3CeramicRelief,bumpScale:.005,roughness:.64,metalness:0,clearcoat:.18,clearcoatRoughness:.42,envMapIntensity:.54,side:THREE.DoubleSide}),
  roofEdge:new THREE.MeshStandardMaterial({color:'#725039',map:l3WoodMap,bumpMap:l3WoodRelief,bumpScale:.010,roughness:.70,envMapIntensity:.76}),gold:new THREE.MeshPhysicalMaterial({color:'#d0ad68',roughness:.35,metalness:.72,clearcoat:.16,clearcoatRoughness:.24,envMapIntensity:1.08}),plaque:lacquerMat('#245e54',.42),dark:mat('#211e19',.96),
  bronze:bronzeMat(.54),bronzeLight:new THREE.MeshStandardMaterial({color:'#b18e58',map:l3MetalMap,bumpMap:l3MetalRelief,roughnessMap:l3MetalRelief,bumpScale:.003,metalness:.76,roughness:.39,envMapIntensity:1.04}),
  banner:new THREE.MeshPhysicalMaterial({color:'#a83d32',map:l3FabricMap,bumpMap:l3FabricRelief,roughnessMap:l3FabricRelief,bumpScale:.006,roughness:.78,metalness:0,sheen:.24,sheenColor:new THREE.Color('#e5b7a0'),sheenRoughness:.72,side:THREE.DoubleSide}),
  fabricRelief:l3FabricRelief,
  silk:new THREE.MeshPhysicalMaterial({color:'#65877d',map:l3FabricMap,bumpMap:l3FabricRelief,roughnessMap:l3FabricRelief,bumpScale:.008,roughness:.58,metalness:0,clearcoat:.12,clearcoatRoughness:.48,sheen:.38,sheenColor:new THREE.Color('#d4e2d6'),sheenRoughness:.56,side:THREE.DoubleSide}),
  paperGold:new THREE.MeshStandardMaterial({color:'#e2c57e',map:l3PaperMap,bumpMap:l3CeramicRelief,bumpScale:.002,roughness:.84,metalness:0,side:THREE.DoubleSide}),
  lion:stoneMat('#b6b0a3',.95),lionLight:stoneMat('#d4ccbc',.92),lionDark:mat('#5f584e',.94),
  water:new THREE.MeshPhysicalMaterial({color:'#456f68',roughness:.17,metalness:0,clearcoat:.38,clearcoatRoughness:.12,envMapIntensity:1.0}),
  lotusLeaf:new THREE.MeshStandardMaterial({color:'#315f3b',roughness:.84,side:THREE.DoubleSide}),lotusStem:mat('#3b6844',.9),lotusPink:mat('#d98da0',.76),lotusGold:mat('#c6a45f',.66),
  bark:woodMat('#674932',.94),pine:mat('#1d5038',.96),pineLight:mat('#376a48',.94),
  lanternGlow:new THREE.MeshPhysicalMaterial({color:'#a34435',map:l3FabricMap,bumpMap:l3FabricRelief,bumpScale:.004,emissive:'#873326',emissiveIntensity:.18,roughness:.84,metalness:0,sheen:.16,side:THREE.DoubleSide})
 };
 // Expand the imperial precinct footprint by roughly 60%, giving the central ritual axis and side gardens substantially more breathing room.
 const base=new THREE.Mesh(new THREE.PlaneGeometry(50,48),level3Mats.ground);base.rotation.x=-Math.PI/2;base.position.y=-.12;base.receiveShadow=true;level3Root.add(base);
 const tileGeo=new THREE.BoxGeometry(1.50,.16,1.50),tiles=new THREE.InstancedMesh(tileGeo,level3Mats.paver,25*23),dummy=new THREE.Object3D();
 let ti=0;
 for(let iz=0;iz<23;iz++)for(let ix=0;ix<25;ix++){
  const x=-19.2+ix*1.6,z=-17.6+iz*1.6;
  const variation=(ix*7+iz*11)%9;
  dummy.position.set(x,-.028+(variation%4)*.003,z);
  dummy.rotation.set(((variation%3)-1)*.0015,((ix+iz)%2)*.025,(((ix*5+iz*3)%5)-2)*.0018);
  const slabScale=.985+variation*.002;dummy.scale.set(slabScale,1,slabScale);
  dummy.updateMatrix();tiles.setMatrixAt(ti,dummy.matrix);
  const shade=.88+((Math.abs(ix-12)*3+iz*5)%9)*.014;tiles.setColorAt(ti,new THREE.Color(shade,shade*.99,shade*.96));ti++;
 }
 tiles.name='Hand-laid grey courtyard pavers';tiles.receiveShadow=true;tiles.castShadow=false;tiles.instanceMatrix.needsUpdate=true;if(tiles.instanceColor)tiles.instanceColor.needsUpdate=true;level3Root.add(tiles);
 level3BuildCourtyardWalls(level3Root);
 // Central axis: a pale stone path connecting the southern gate and the main hall.
 for(let i=0;i<10;i++)addBox(level3Root,'Central processional path slab '+i,[4.0,.08,1.22],[0,.065,10.1-i*1.42],i%2?level3Mats.stoneLight:level3Mats.stone);
 level3BuildMainHall(level3Root);
 // Keep the southern entrance open: the foreground gatehouse building has been removed.
 // The paired perimeter walls already leave a central passage for the emperor's procession.
 level3BuildCoveredWalkways(level3Root);
 level3BuildShrineTablet(level3Root);
 // Courtyard gardens, pavilions, pines, lions and lanterns are mirrored across the north-south central axis.
 for(const side of [-1,1]){level3BuildPond(level3Root,side*11.0,-5.2);level3BuildPavilion(level3Root,side*12.35,-10.7);}
 for(const z of [-11.3,7.6])for(const side of [-1,1])level3BuildTree(level3Root,side*19.15,z,z<0?.78:.84);
 level3BuildLion(level3Root,-9.0,5.7,1);level3BuildLion(level3Root,9.0,5.7,-1);
 // Paired bronze ritual cauldrons frame the southern ceremonial approach.
 level3BuildBronzeCauldron(level3Root,-8.65,10.4);level3BuildBronzeCauldron(level3Root,8.65,10.4);
 for(const z of [-1.1,2.8])for(const side of [-1,1])level3BuildLantern(level3Root,side*(z<0?13.1:7.0),z);
 level3BuildSacrificeTable(level3Root);
 level3AddOfficial();
 // Unify the entire third-level world with a soft, stepped cartoon render style.
 // No palette tint is applied here, so the authored Ming-palace colours remain intact.
 level3ApplyCartoonStyle(level3Root,'scene',0);
 level3Built=true;window.__suisuiLevel3Built=true;
}
function level3MoveCenserDuckCanvasTo(hostId){
 // The original 3D guide is reserved for ritual-step dialogue, never the censer introduction.
 if(hostId==='level3CenserGuideAvatar')hostId='level3DuckRitualAvatar';
 const canvas=$('level3CenserGuideDuckCanvas'),host=$(hostId);
 if(!canvas||!host)return false;
 if(canvas.parentElement!==host)host.appendChild(canvas);
 requestAnimationFrame(()=>{
  level3ResizeCenserGuideDuck();
  if(level3CenserGuideDuckRenderer&&level3CenserGuideDuckScene&&level3CenserGuideDuckCamera)
   level3CenserGuideDuckRenderer.render(level3CenserGuideDuckScene,level3CenserGuideDuckCamera);
 });
 return true;
}
function level3HideRitualDuckGuide(){
 clearTimeout(level3DuckGuideTimer);level3DuckGuideTimer=0;
 const guide=$('level3DuckRitualGuide'),overlay=$('level3SceneOverlay');
 if(guide){guide.classList.remove('show','is-warning','is-accepted','is-step-intro');guide.setAttribute('aria-hidden','true');}
 if(overlay)overlay.classList.remove('duck-guide-active');
 const finale=$('level3CenserGuidePanel');
 if(!finale||finale.hidden||!finale.classList.contains('show'))level3StopCenserGuideDuck();
}
function level3ShowRitualDuckGuide(kind,markerId){
 const guide=$('level3DuckRitualGuide'),overlay=$('level3SceneOverlay');
 if(!guide)return;
 clearTimeout(level3DuckGuideTimer);
 const title=$('level3DuckRitualTitle'),text=$('level3DuckRitualText'),kicker=$('level3DuckRitualKicker');
 guide.classList.remove('is-warning','is-accepted','is-step-intro');
 if(kind==='wrong'){
  if(kicker)kicker.textContent='SUISUI DUCK · A GENTLE REMINDER';
  if(title)title.textContent='Let’s follow the ritual in order';
  if(text)text.textContent='Every rite has its order. Follow the sequence, and let each offering show your respect.';
  guide.classList.add('is-warning');
 }else{
  const copy=LEVEL3_DUCK_RITUAL_GUIDES[markerId];if(!copy)return;
  if(kicker)kicker.textContent=kind==='step'?'SUISUI DUCK · STEP GUIDE':'SUISUI DUCK · RITUAL GUIDE';
  if(title)title.textContent=copy.title;
  if(text)text.textContent=copy.text;
  guide.classList.add(kind==='step'?'is-step-intro':'is-accepted');
 }
 guide.setAttribute('aria-hidden','false');guide.classList.remove('show');
 if(overlay)overlay.classList.add('duck-guide-active');
 level3MoveCenserDuckCanvasTo('level3DuckRitualAvatar');
 requestAnimationFrame(()=>{
  guide.classList.add('show');
  level3StartCenserGuideDuck();
 });
 level3DuckGuideTimer=setTimeout(level3HideRitualDuckGuide,kind==='wrong'?5600:8200);
}
function level3SetNotice(message){
 const node=$('level3RitualNotice');if(!node)return;node.textContent=message;node.classList.add('show');clearTimeout(level3RitualNoticeTimer);level3RitualNoticeTimer=setTimeout(()=>node.classList.remove('show'),2600);
}
function level3PrimeCeremonialAudio(){
 try{const AudioCtx=window.AudioContext||window.webkitAudioContext;if(!AudioCtx)return false;if(!level3AudioContext)level3AudioContext=new AudioCtx();if(level3AudioContext.state==='suspended')level3AudioContext.resume().catch(()=>{});return true;}catch(_){return false;}
}
function level3PlayCeremonialCue(kind='welcome'){
 try{
  if(!level3PrimeCeremonialAudio())return;
  const ctx=level3AudioContext;
  const play=()=>{
   const notes=kind==='sendoff'?[587.33,493.88,392.00,329.63]:[329.63,392.00,493.88,587.33];
   const start=ctx.currentTime+.025;
   notes.forEach((frequency,index)=>{
    const at=start+index*.22;
    [[1,.052],[2.38,.018],[3.72,.009]].forEach(([ratio,volume])=>{
     const osc=ctx.createOscillator(),gain=ctx.createGain();osc.type='sine';osc.frequency.setValueAtTime(frequency*ratio,at);
     gain.gain.setValueAtTime(.0001,at);gain.gain.exponentialRampToValueAtTime(volume,at+.018);gain.gain.exponentialRampToValueAtTime(.0001,at+.72);
     osc.connect(gain);gain.connect(ctx.destination);osc.start(at);osc.stop(at+.74);
    });
   });
   const drum=ctx.createOscillator(),drumGain=ctx.createGain(),t=start+.02;drum.type='sine';drum.frequency.setValueAtTime(104,t);drum.frequency.exponentialRampToValueAtTime(58,t+.18);drumGain.gain.setValueAtTime(.0001,t);drumGain.gain.exponentialRampToValueAtTime(.055,t+.012);drumGain.gain.exponentialRampToValueAtTime(.0001,t+.22);drum.connect(drumGain);drumGain.connect(ctx.destination);drum.start(t);drum.stop(t+.24);
  };
  if(ctx.state==='suspended')ctx.resume().then(play).catch(()=>{});else play();
 }catch(error){console.warn('Ceremonial audio cue unavailable:',error);}
}
function level3CurrentExpectedMarker(){return level3RitualStep>=1&&level3RitualStep<=4?level3RitualStep:null;}
function level3UpdateMarkerMap(){
 const expected=level3CurrentExpectedMarker();
 document.querySelectorAll('.l3MarkerMap>div').forEach((node,index)=>{
  node.classList.toggle('is-current',expected===index+1);
  const completeThrough=expected===null?Math.min(4,Math.max(0,level3RitualStep-1)):expected-1;
  node.classList.toggle('is-complete',index+1<=completeThrough);
 });
}
let level3OfferingHighlightRAF=0;
const LEVEL3_STEP_TARGET_ITEMS={1:['incense'],2:['jade','silk'],3:['meat','grain'],4:['cup1','cup2','cup3']};
// The exact item to click always follows the eight-stage ritual order.
// Offering stages allow one glowing item at a time; the other four stages
// use the emperor or the prayer scroll as their actual click targets.
function level3CurrentClickTargetKey(){
 switch(level3RitualStep){
  case 0:case 5:case 7:return 'emperor';
  case 1:return 'incense';
  case 2:return level3RitualItems.jade?.userData?.l3Placed?'silk':'jade';
  case 3:return level3RitualItems.meat?.userData?.l3Placed?'grain':'meat';
  case 4:return ['cup1','cup2','cup3'].find(k=>!level3RitualItems[k]?.userData?.l3Placed)||null;
  case 6:return 'prayer';
  default:return null;
 }
}
function level3IsClickStageReady(){
 const overlay=$('level3SceneOverlay');
 return !!overlay&&overlay.classList.contains('show')&&!overlay.classList.contains('l3-environment-only')&&!overlay.classList.contains('censer-finale')&&!level3CenserIntroPending&&!level3RitualCautionActive;
}
function level3CurrentClickObject(key=level3CurrentClickTargetKey()){
 if(key==='emperor')return level3Emperor;
 if(key==='prayer')return level3PrayerScroll;
 return key?level3RitualItems[key]:null;
}
const LEVEL3_TARGET_NAMES={emperor:'EMPEROR',prayer:'PRAYER SCROLL',incense:'INCENSE',jade:'JADE BI',silk:'SILK',meat:'MEAT',grain:'GRAIN',cup1:'FIRST WINE CUP',cup2:'SECOND WINE CUP',cup3:'THIRD WINE CUP'};
function level3ClickHintForKey(key){
 if(!key)return 'Wait for the current action to finish.';
 const label=LEVEL3_TARGET_NAMES[key]||'OBJECT';
 const marker=level3CurrentExpectedMarker();
 if(level3InputChoicePending)return 'Choose Mouse or Camera Recognition in Suisui Duck’s speech bubble.';
 if(marker!==null&&level3StepInputMode==='marker')return 'Scan ID'+(marker+2)+' for the glowing '+label.toLowerCase()+'.';
 return 'Click the glowing '+label.toLowerCase()+' in the scene.';
}
function level3EnsureStageFocusHighlight(item,key){
 if(!THREE||!item||item.userData.l3StageFocus)return;
 const focus=new THREE.Group();focus.name='Click target glow · '+key;
 const isEmperor=key==='emperor',r=isEmperor?.79:.49;
 const ringMaterial=new THREE.MeshBasicMaterial({color:0xffaa32,transparent:true,opacity:.93,side:THREE.DoubleSide,depthWrite:false,depthTest:false});
 const ring=new THREE.Mesh(new THREE.RingGeometry(r*.77,r,64),ringMaterial);
 ring.rotation.x=-Math.PI/2;ring.position.y=isEmperor?.10:.12;ring.renderOrder=52;focus.add(ring);
 const beamMaterial=new THREE.MeshBasicMaterial({color:0xffd583,transparent:true,opacity:.17,side:THREE.DoubleSide,depthWrite:false,depthTest:false});
 const beam=new THREE.Mesh(new THREE.CylinderGeometry(.10,r*.50,isEmperor?2.5:.68,32,1,true),beamMaterial);
 beam.position.y=isEmperor?1.40:.49;beam.renderOrder=48;focus.add(beam);
 const markerMaterial=new THREE.MeshBasicMaterial({color:0xffd27a,transparent:true,opacity:.98,depthWrite:false,depthTest:false});
 const marker=new THREE.Mesh(new THREE.OctahedronGeometry(isEmperor?.19:.12,0),markerMaterial);
 const baseY=isEmperor?3.25:.96;
 marker.position.y=baseY;marker.renderOrder=56;focus.add(marker);
 focus.userData={ring,beam,marker,baseY};focus.visible=false;item.add(focus);item.userData.l3StageFocus=focus;
}
// Once the player successfully activates a CLICK label or its 3D object, hide
// that exact prompt immediately. The animation loop must not redraw the old
// prompt while the operation is in flight; a different target/step may show.
let level3ClickHintDismissedToken=null;
function level3DismissClickHint(key=level3CurrentClickTargetKey()){
 if(!key)return;
 level3ClickHintDismissedToken=level3RitualStep+':'+key;
 const hint=$('level3TargetClickHint');
 if(hint){hint.hidden=true;hint.setAttribute('aria-hidden','true');}
}
// A short floating label is anchored to the 3D target (not to the marker panel).
function level3PositionClickHint(){
 const hint=$('level3TargetClickHint'),canvas=$('level3SceneCanvas'),host=$('level3SceneCanvasWrap');
 if(!hint||!canvas||!host||!level3Camera||!THREE)return;
 const key=level3CurrentClickTargetKey(),item=level3CurrentClickObject(key);
 if(!key||!item||!level3IsClickStageReady()||!level3DuckSpeechCanAct()||level3RitualAdvancePending||level3RitualBusy||level3OfferingActionBusy||level3InputChoicePending||(level3IsOfferingModeStage()&&level3StepInputMode!=='mouse')||!item.visible||level3ClickHintDismissedToken===level3RitualStep+':'+key){hint.hidden=true;hint.setAttribute('aria-hidden','true');return;}
 const bounds=canvas.getBoundingClientRect(),origin=host.getBoundingClientRect();
 if(!bounds.width||!bounds.height){hint.hidden=true;return;}
 const pos=item.getWorldPosition(new THREE.Vector3());
 pos.y+=key==='emperor'?3.55:key==='prayer'?1.05:(/^cup/.test(key)?1.01:1.11);
 pos.project(level3Camera);
 if(pos.z>1||pos.z< -1||Math.abs(pos.x)>1.12||Math.abs(pos.y)>1.12){hint.hidden=true;return;}
 const left=(pos.x*.5+.5)*bounds.width+bounds.left-origin.left;
 const top=(-pos.y*.5+.5)*bounds.height+bounds.top-origin.top;
 hint.textContent='CLICK · '+(LEVEL3_TARGET_NAMES[key]||key.toUpperCase());
 hint.style.left=Math.min(bounds.width-80,Math.max(80,left))+'px';
 hint.style.top=Math.min(bounds.height-65,Math.max(72,top))+'px';
 hint.hidden=false;hint.setAttribute('aria-hidden','false');
}
function level3EnsureOfferingHighlight(item,key){
 if(!item||item.userData.l3HighlightGroup||!THREE)return;
 const group=new THREE.Group();group.name='Animated golden target highlight · '+key;
 // Items sit at slightly different local heights; align every ring with the altar tabletop.
 const ringY=(key==='incense'?1.575:1.135)-item.position.y;
 const radius=({incense:.62,jade:.59,silk:.58,meat:.57,grain:.52,cup1:.31,cup2:.31,cup3:.31})[key]||.5;
 const ringMaterial=new THREE.MeshBasicMaterial({color:0xffd27a,transparent:true,opacity:.94,side:THREE.DoubleSide,depthWrite:false,depthTest:false});
 const ring=new THREE.Mesh(new THREE.RingGeometry(radius*.78,radius,56),ringMaterial);
 ring.rotation.x=-Math.PI/2;ring.position.y=ringY;ring.renderOrder=30;group.add(ring);
 const orbitMaterial=new THREE.MeshBasicMaterial({color:0xffefbd,transparent:true,opacity:.88,side:THREE.DoubleSide,depthWrite:false,depthTest:false});
 const orbit=new THREE.Mesh(new THREE.TorusGeometry(radius*.69,.022,8,56),orbitMaterial);
 orbit.rotation.x=Math.PI/2;orbit.position.y=ringY+.018;orbit.renderOrder=31;group.add(orbit);
 const beamMaterial=new THREE.MeshBasicMaterial({color:0xffd27a,transparent:true,opacity:.13,side:THREE.DoubleSide,depthWrite:false,depthTest:true});
 const beam=new THREE.Mesh(new THREE.CylinderGeometry(.045,.19,.72,24,1,true),beamMaterial);
 beam.position.y=ringY+.40;beam.renderOrder=20;group.add(beam);
 const markerMaterial=new THREE.MeshBasicMaterial({color:0xffedb4,transparent:true,opacity:.96,depthWrite:false});
 const marker=new THREE.Mesh(new THREE.OctahedronGeometry(.105,0),markerMaterial);
 marker.position.y=ringY+.86;marker.renderOrder=32;group.add(marker);
 group.userData={ring,orbit,beam,marker,baseY:ringY};
 item.add(group);item.userData.l3HighlightGroup=group;
}
function level3UpdateOfferingHighlights(){
 const key=level3CurrentClickTargetKey(),stageReady=level3IsClickStageReady();let anyActive=false;
 Object.entries(level3RitualItems||{}).forEach(([itemKey,item])=>{
  if(!item)return;
  level3EnsureOfferingHighlight(item,itemKey);
  // Do NOT highlight silk before jade, grain before meat or all three cups at once.
  const show=stageReady&&!level3InputChoicePending&&itemKey===key&&!level3RitualBusy&&!level3OfferingActionBusy&&
   !item.userData.l3Placed&&!item.userData.l3Moving&&item.visible;
  if(item.userData.l3HighlightGroup)item.userData.l3HighlightGroup.visible=show;
  if(show)anyActive=true;
 });
 for(const [focusKey,item] of [['emperor',level3Emperor],['prayer',level3PrayerScroll]]){
  if(!item)continue;
  level3EnsureStageFocusHighlight(item,focusKey);
  const focus=item.userData.l3StageFocus;
  const show=stageReady&&key===focusKey&&!level3RitualBusy&&!level3OfferingActionBusy&&item.visible;
  if(focus)focus.visible=show;
  if(show)anyActive=true;
 }
 if(anyActive&&!level3OfferingHighlightRAF)level3OfferingHighlightRAF=requestAnimationFrame(level3AnimateOfferingHighlights);
 if(!anyActive&&level3OfferingHighlightRAF){cancelAnimationFrame(level3OfferingHighlightRAF);level3OfferingHighlightRAF=0;}
 level3PositionClickHint();
}
function level3AnimateOfferingHighlights(now){
 const overlay=$('level3SceneOverlay');
 if(!overlay||!overlay.classList.contains('show')){level3OfferingHighlightRAF=0;return;}
 const key=level3CurrentClickTargetKey();let any=false;
 const pulse=1+Math.sin(now*.0042)*.085;
 Object.entries(level3RitualItems||{}).forEach(([itemKey,item])=>{
  const g=item&&item.userData.l3HighlightGroup;
  if(!g||!g.visible||itemKey!==key)return;
  any=true;
  g.userData.ring.scale.set(pulse,1,pulse);
  g.userData.orbit.scale.setScalar(1+Math.sin(now*.0032+itemKey.length)*.10);
  g.userData.beam.material.opacity=.09+(Math.sin(now*.0038+itemKey.length)*.5+.5)*.075;
  g.userData.marker.position.y=g.userData.baseY+.86+Math.sin(now*.004+itemKey.length)*.045;
  g.userData.marker.rotation.y=now*.0012;
 });
 for(const focusKey of ['emperor','prayer']){
  const item=level3CurrentClickObject(focusKey),g=item&&item.userData.l3StageFocus;
  if(!g||!g.visible||key!==focusKey)continue;
  any=true;
  g.userData.ring.scale.set(pulse,pulse,pulse);
  g.userData.beam.material.opacity=.12+.07*(.5+.5*Math.sin(now*.003));
  g.userData.marker.position.y=g.userData.baseY+.07*Math.sin(now*.004);
  g.userData.marker.rotation.y=now*.0015;
 }
 level3PositionClickHint();
 if(!any){level3OfferingHighlightRAF=0;return;}
 level3RequestRender();level3OfferingHighlightRAF=requestAnimationFrame(level3AnimateOfferingHighlights);
}

function level3UpdateRitualUI(){
 level3UpdateMarkerMap();
 const step=LEVEL3_RITUAL_STEPS[level3RitualStep];if(!step)return;
 const pill=$('level3StepPill'),title=$('level3StepTitle'),text=$('level3StepText'),intro=$('level3ActionIntro'),fill=$('level3ProgressFill'),rail=$('level3EightSteps'),actions=$('level3ItemActions'),action=$('level3StepAction'),hint=$('level3InputHint');
 const guideCard=document.querySelector('#level3RitualHUD .l3GuideCard');
 if(pill)pill.textContent=`STEP ${String(level3RitualStep+1).padStart(2,'0')} OF 08`;
 if(title)title.textContent=step.title;
 if(text){text.textContent=step.description||'';text.hidden=!step.description;if(guideCard)guideCard.classList.toggle('no-step-description',!step.description);}
 if(intro)intro.textContent=level3ClickHintForKey(level3CurrentClickTargetKey());
 if(fill)fill.style.width=((level3RitualStep+1)/8*100)+'%';
 if(rail){rail.innerHTML='';for(let i=0;i<8;i++){const d=document.createElement('span');d.className='l3StepDot'+(i<level3RitualStep?' done':i===level3RitualStep?' current':'');d.textContent=String(i+1).padStart(2,'0');d.title=LEVEL3_RITUAL_STEPS[i].title;rail.appendChild(d);}}
 if(actions)actions.replaceChildren(); // All step buttons removed: interact with the glowing scene object.
 if(action){action.hidden=true;action.disabled=true;}
 if(hint)hint.textContent=level3ClickHintForKey(level3CurrentClickTargetKey());
 level3UpdateOfferingHighlights();
}
function level3MoveItem(key,destination,duration=520,onDone=null){
 const item=level3RitualItems[key];if(!item||item.userData.l3Moving)return;if(!destination){item.visible=false;if(onDone)onDone();return;}
 item.userData.l3Moving=true;level3UpdateOfferingHighlights();const from=item.position.clone(),to=destination.clone(),start=performance.now();
 const tick=now=>{const t=Math.min(1,(now-start)/duration),e=t*t*(3-2*t);item.position.lerpVectors(from,to,e);item.position.y+=Math.sin(t*Math.PI)*.24;level3RequestRender();if(t<1)requestAnimationFrame(tick);else{item.position.copy(to);item.userData.l3Moving=false;item.userData.l3Placed=true;if(key==='incense'&&level3IncenseHolder)level3IncenseHolder.visible=false;if(/^cup/.test(key)){/* Keep the imported cup upright, with its flat base seated on the 1.515 tabletop plane. */item.rotation.set(0,0,0);item.position.y=1.515;}if(onDone)onDone();}};requestAnimationFrame(tick);
}
function level3CheckInteractionComplete(){
 const advanceAfterGuideLine=message=>{
  if(level3RitualAdvancePending)return;
  level3RitualAdvancePending=true;
  const stepAtSchedule=level3RitualStep;
  const token=++level3RitualAdvanceToken;
  const waitForLine=window.level3DuckSpeechWait?window.level3DuckSpeechWait():Promise.resolve();
  waitForLine.then(()=>{
   if(token!==level3RitualAdvanceToken)return;
   if(currentLevel!==3||level3RitualStep!==stepAtSchedule){
    level3RitualAdvancePending=false;
    return;
   }
   level3RitualAdvancePending=false;
   level3AdvanceRitual(message);
  });
 };
 if(level3RitualStep===1&&level3RitualItems.incense?.userData.l3Placed){
  if(level3CenserSmoke)level3CenserSmoke.visible=true;
  level3ApplyIncenseBurnState();
  advanceAfterGuideLine('The incense is now burning in the bronze censer.');
 }
 if(level3RitualStep===2&&level3RitualItems.jade?.userData.l3Placed&&level3RitualItems.silk?.userData.l3Placed){
  advanceAfterGuideLine('The jade bi and silk have been presented.');
 }
 if(level3RitualStep===3&&level3RitualItems.meat?.userData.l3Placed&&level3RitualItems.grain?.userData.l3Placed){
  advanceAfterGuideLine('The sacrificial meat and grain are in place.');
 }
 if(level3RitualStep===4&&['cup1','cup2','cup3'].every(k=>level3RitualItems[k]?.userData.l3Placed)){
  advanceAfterGuideLine('All three libations have been offered.');
 }
}
function level3PrepareEmperorFadeMaterials(){
 if(!level3Emperor)return [];
 const states=[];
 level3Emperor.traverse(node=>{
  if(!node.isMesh||!node.material)return;
  // Clone per-mesh materials so fading the emperor never changes shared
  // robe/trim materials used by the surrounding court officials.
  if(node.userData.l3EmperorOriginalCastShadow===undefined)
   node.userData.l3EmperorOriginalCastShadow=node.castShadow;
  if(!node.userData.l3EmperorFadeMaterialCloned){
   const source=node.material;
   node.material=Array.isArray(source)?source.map(material=>material?.clone?material.clone():material):(source.clone?source.clone():source);
   node.userData.l3EmperorFadeMaterialCloned=true;
  }
  const materials=Array.isArray(node.material)?node.material:[node.material];
  materials.forEach(material=>{
   if(!material)return;
   if(!material.userData.l3EmperorFadeBase){
    material.userData.l3EmperorFadeBase={opacity:material.opacity,transparent:material.transparent,depthWrite:material.depthWrite};
   }
   states.push({material,base:material.userData.l3EmperorFadeBase});
  });
 });
 return states;
}
function level3ApplyEmperorOpacity(opacity,states){
 const alpha=THREE.MathUtils.clamp(opacity,0,1);
 states.forEach(({material,base})=>{
  const nextTransparent=base.transparent||alpha<.999;
  if(material.transparent!==nextTransparent)material.transparent=nextTransparent;
  material.opacity=base.opacity*alpha;
  // Disable depth writes while translucent to avoid the fading figure leaving
  // opaque-looking fragments over the three cups.
  material.depthWrite=alpha<.999?false:base.depthWrite;
  material.needsUpdate=true;
 });
 // A nearly invisible emperor must not leave an opaque-looking silhouette in
 // the shadow map. Restore his original shadow setting after the prayer burns.
 if(level3Emperor)level3Emperor.traverse(node=>{
  if(node.isMesh && node.userData.l3EmperorOriginalCastShadow!==undefined)
   node.castShadow=alpha>.10&&node.userData.l3EmperorOriginalCastShadow;
 });
 level3EmperorOpacity=alpha;
 level3RequestRender();
}
function level3TweenEmperorOpacity(targetOpacity,duration=520,onDone){
 const states=level3PrepareEmperorFadeMaterials();
 if(!states.length){level3EmperorOpacity=targetOpacity;if(onDone)onDone();return;}
 if(level3EmperorFadeRAF){cancelAnimationFrame(level3EmperorFadeRAF);level3EmperorFadeRAF=0;}
 const from=level3EmperorOpacity,to=THREE.MathUtils.clamp(targetOpacity,0,1),start=performance.now();
 const frame=now=>{
  const t=duration<=0?1:Math.min(1,(now-start)/duration);
  const eased=level3EaseCinematic(t);
  level3ApplyEmperorOpacity(from+(to-from)*eased,states);
  if(t<1)level3EmperorFadeRAF=requestAnimationFrame(frame);
  else{
   level3EmperorFadeRAF=0;
   level3ApplyEmperorOpacity(to,states);
   if(onDone)onDone();
  }
 };
 level3EmperorFadeRAF=requestAnimationFrame(frame);
}

function level3RunOfferingCloseup(keyOrKeys,onDone){
 const keys=(Array.isArray(keyOrKeys)?keyOrKeys:[keyOrKeys]).filter(key=>['incense','jade','silk','meat','grain','cup1','cup2','cup3'].includes(key));
 const items=keys.map(key=>level3RitualItems[key]).filter(Boolean);
 if(!items.length||!level3Camera||!level3Target){if(onDone)onDone();return;}
 // Build one shared focus box so the three libation cups are framed together, not one at a time.
 const bounds=new THREE.Box3();
 items.forEach(item=>{item.updateMatrixWorld(true);bounds.union(new THREE.Box3().setFromObject(item));});
 const focus=bounds.isEmpty()?items[0].getWorldPosition(new THREE.Vector3()):bounds.getCenter(new THREE.Vector3());
 const sphere=new THREE.Sphere();bounds.getBoundingSphere(sphere);
 if(!Number.isFinite(focus.x)||!Number.isFinite(focus.y)||!Number.isFinite(focus.z)){if(onDone)onDone();return;}
 const isIncense=keys.length===1&&keys[0]==='incense';
 const isCupGroup=keys.length>1&&keys.every(key=>/^cup/.test(key));
 const isCup=keys.length===1&&/^cup/.test(keys[0]);
 const shotFov=isIncense?35:(isCupGroup?38:(isCup?30:33));
 const radius=Math.max(.18,Number.isFinite(sphere.radius)?sphere.radius:.28);
 const distance=isCupGroup
  ?THREE.MathUtils.clamp(radius/Math.tan(THREE.MathUtils.degToRad(shotFov*.5))*1.16,3.15,5.2)
  :THREE.MathUtils.clamp(radius/Math.tan(THREE.MathUtils.degToRad(shotFov*.5))*(isIncense?1.08:.55),isIncense?2.75:(isCup?2.35:2.55),isIncense?3.65:(isCup?3.05:3.85));
 const homePosition=level3Camera.position.clone(),homeTarget=level3Target.clone(),homeFov=level3Camera.fov;
 const viewDirection=homePosition.clone().sub(homeTarget).normalize();
 // Keep the wine-cup detail shot on the same courtyard-facing side as the
 // established scene camera. Briefly fading the emperor keeps the cups visible,
 // so the camera does not need to travel around to the opposite side of the altar.
 const closePosition=focus.clone().addScaledVector(viewDirection,distance);
 const token=++level3OfferingShotToken;
 // For the grouped wine-cup detail shot, softly fade the emperor so the three
 // cups remain completely visible. The figure returns after the camera returns.
 if(isCupGroup)level3TweenEmperorOpacity(.075,560);
 // Use a gentle, longer approach and return so each detail shot feels deliberate rather than abrupt.
 level3TweenCameraPose(closePosition,focus,1500,()=>{
  if(token!==level3OfferingShotToken)return;
  level3OfferingShotTimer=setTimeout(()=>{
   level3OfferingShotTimer=0;if(token!==level3OfferingShotToken)return;
   level3TweenCameraPose(homePosition,homeTarget,1440,()=>{
    if(token!==level3OfferingShotToken)return;
    if(level3Camera){level3Camera.fov=homeFov;level3Camera.updateProjectionMatrix();}
    const finishShot=()=>{level3RequestRender();if(onDone)onDone();};
    if(isCupGroup)level3TweenEmperorOpacity(1,620,finishShot);
    else finishShot();
   },homeFov);
  },1000);
 },shotFov);
}
function level3PlaceOfferingWithCloseup(key,duration,onDone,onPlaced=null){
 const item=level3RitualItems[key];if(!item||item.userData.l3Placed||item.userData.l3Moving)return;
 level3OfferingActionBusy=true;level3UpdateRitualUI();
 level3MoveItem(key,item.userData.l3Destination,duration,()=>{
  // Trigger the matching Suisui Duck reaction at the exact moment the offering lands,
  // before the camera close-up begins. Mouse and marker controls share this timing.
  if(onPlaced)onPlaced();
  level3UpdateRitualUI();
  const isCup=/^cup/.test(key);
  const allCupsPlaced=['cup1','cup2','cup3'].every(cupKey=>level3RitualItems[cupKey]?.userData.l3Placed);
  // Let cups 1 and 2 finish without a camera shot. Once cup 3 lands, show one group close-up.
  if(isCup&&!allCupsPlaced){
   level3OfferingActionBusy=false;level3UpdateRitualUI();if(onDone)onDone();return;
  }
  if(key==='incense'&&level3IncenseHolder)level3IncenseHolder.visible=false;
  const shotTarget=isCup?['cup1','cup2','cup3']:key;
  level3RunOfferingCloseup(shotTarget,()=>{
   level3OfferingActionBusy=false;level3UpdateRitualUI();if(onDone)onDone();
  });
 });
}
function level3SelectRitualItem(key,source='mouse'){
 if(level3RitualBusy||level3OfferingActionBusy)return false;
 if(!level3CanUseInput(source))return false;
 const expected={1:['incense'],2:['jade','silk'],3:['meat','grain'],4:['cup1','cup2','cup3']}[level3RitualStep];
 if(!expected||!expected.includes(key)){level3SetNotice('Not part of this step. Follow the prompt.');return false;}
 const item=level3RitualItems[key];if(!item||item.userData.l3Placed||item.userData.l3Moving){level3SetNotice('Already placed or moving.');return false;}
 if(level3RitualStep===1&&key==='incense')level3PlayCeremonialCue('welcome');
 if(level3RitualStep===4){const next=['cup1','cup2','cup3'].find(k=>!level3RitualItems[k]?.userData.l3Placed);if(next!==key){level3SetNotice('Offer cups in order: 1, 2, 3.');return false;}}
 const ritualStepAtSelection=level3RitualStep;
 level3PlaceOfferingWithCloseup(key,source==='marker'?260:520,()=>{
  level3SetNotice(key==='incense'?'Incense placed.':key==='jade'?'Jade placed.':key==='silk'?'Silk placed.':key==='meat'?'Meat placed.':key==='grain'?'Grain placed.':'Wine offered.');
  level3CheckInteractionComplete();
 },()=>{
  if(ritualStepAtSelection>=1&&ritualStepAtSelection<=4){
   const mode=source==='marker'?'marker':'mouse';
   const message=level3DuckSuccessSpeech(key,ritualStepAtSelection,mode);
   window.level3DuckSpriteStepFeedback?.('correct',{step:ritualStepAtSelection,target:key,input:mode,message});
  }
 });
 return true;
}
function level3AdvanceRitual(message){
 if(level3RitualBusy)return;
 const completedStep=level3RitualStep+1;
 level3RitualStep=Math.min(7,level3RitualStep+1);
 if(level3RitualStep===1){
  level3StepInputMode=null;
  level3InputChoicePending=true;
 }else if(level3RitualStep===5){
  level3StepInputMode='mouse';
  level3InputChoicePending=false;
  level3StopMarkerCamera();
  level3SetNotice('Steps 2–5 complete. Mouse control restored.');
 }
 level3SyncInputModeUI();
 // Step 07: Fade the emperor almost completely out BEFORE the player needs
 // to inspect/click the prayer scroll. Keep him faint for the entire burn.
 // Step 08: Restore the emperor for the final clickable withdrawal action.
 if(level3RitualStep===6)level3TweenEmperorOpacity(.025,640);
 else if(completedStep===7)level3TweenEmperorOpacity(1,680);
 // Once Step 02 (the incense offering) is complete, keep the incense burning inside
 // the censer and hide only the portable holder base.
 if(completedStep===2&&level3IncenseHolder)level3IncenseHolder.visible=false;
 level3ApplyIncenseBurnState();
 level3UpdateRitualUI();
 level3ShowRitualDuckGuide('step',level3RitualStep);
 if(message)level3SetNotice(message);level3RequestRender();
}
function level3RunProcession(){
 if(level3RitualBusy||level3RitualStep!==0)return;level3PrimeCeremonialAudio();level3RitualBusy=true;level3UpdateRitualUI();
 if(!level3Emperor){level3RitualBusy=false;level3AdvanceRitual('The emperor has entered the altar.');return;}
 const start=level3Emperor.position.z,target=8.0,begin=performance.now(),duration=2400;
 const frame=now=>{const t=Math.min(1,(now-begin)/duration),e=t*t*(3-2*t);level3Emperor.position.z=start+(target-start)*e;level3Emperor.position.y=.05+Math.sin(t*Math.PI)*.06;level3RequestRender();if(t<1)requestAnimationFrame(frame);else{level3Emperor.position.set(0,.05,target);level3RitualBusy=false;level3AdvanceRitual('The emperor has reached the altar. Welcome the spirits and offer incense next.');}};requestAnimationFrame(frame);
}
function level3RunBow(){
 if(level3RitualBusy||level3RitualStep!==5)return;level3RitualBusy=true;level3UpdateRitualUI();const people=[level3Emperor,...level3CourtOfficials].filter(Boolean),start=performance.now(),duration=1700;
 const frame=now=>{const t=Math.min(1,(now-start)/duration),e=Math.sin(t*Math.PI);people.forEach((p,i)=>{p.rotation.x=-.24*e;p.position.y=.05-.035*e;});level3RequestRender();if(t<1)requestAnimationFrame(frame);else{people.forEach(p=>{p.rotation.x=0;p.position.y=.05;});level3RitualBusy=false;level3AdvanceRitual('The emperor and officials have bowed and the prayer has been read.');}};requestAnimationFrame(frame);
}
function level3RunBurnPrayer(){
 if(level3RitualBusy||level3RitualStep!==6)return;level3PlayCeremonialCue('sendoff');level3RitualBusy=true;level3UpdateRitualUI();if(level3PrayerFlame)level3PrayerFlame.visible=true;if(level3CenserSmoke)level3CenserSmoke.visible=true;level3SetNotice('Burning the prayer…');
 const start=performance.now(),duration=2300;const frame=now=>{const t=Math.min(1,(now-start)/duration);if(level3PrayerScroll){level3PrayerScroll.scale.set(1-t*.8,1-t*.8,1-t*.8);level3PrayerScroll.position.y=1.62+t*.22;}if(level3PaperOfferings){level3PaperOfferings.scale.setScalar(1-t*.72);level3PaperOfferings.position.y=1.10+t*.36;}if(level3PrayerFlame)level3PrayerFlame.scale.set(1,1+.18*Math.sin(now*.014),1);level3RequestRender();if(t<1)requestAnimationFrame(frame);else{if(level3PrayerScroll)level3PrayerScroll.visible=false;if(level3PaperOfferings)level3PaperOfferings.visible=false;level3RitualBusy=false;level3AdvanceRitual('The prayer scroll and designated paper offerings have been burned. The spirits have been sent off.');}};requestAnimationFrame(frame);
}
function level3EaseCinematic(t){
 const x=THREE.MathUtils.clamp(t,0,1);
 return x*x*x*(x*(x*6-15)+10); // quintic smootherstep: zero velocity and acceleration at both ends
}
function level3TweenCameraPose(toPosition,toTarget,duration,onDone,toFov=null){
 if(!level3Camera||!level3Target){if(onDone)onDone();return;}
 if(level3ShowcaseRAF){cancelAnimationFrame(level3ShowcaseRAF);level3ShowcaseRAF=0;}
 const fromPosition=level3Camera.position.clone(),fromTarget=level3Target.clone(),fromFov=level3Camera.fov,targetFov=Number.isFinite(toFov)?toFov:fromFov,start=performance.now();
 const frame=now=>{
  const t=Math.min(1,(now-start)/duration),e=level3EaseCinematic(t);
  level3Camera.position.lerpVectors(fromPosition,toPosition,e);
  level3Target.lerpVectors(fromTarget,toTarget,e);
  level3Camera.fov=fromFov+(targetFov-fromFov)*e;level3Camera.updateProjectionMatrix();
  level3Camera.lookAt(level3Target);level3RequestRender();
  if(t<1)level3ShowcaseRAF=requestAnimationFrame(frame);
  else{level3Camera.position.copy(toPosition);level3Target.copy(toTarget);level3Camera.fov=targetFov;level3Camera.updateProjectionMatrix();level3Camera.lookAt(level3Target);level3ShowcaseRAF=0;level3RequestRender();if(onDone)onDone();}
 };
 level3ShowcaseRAF=requestAnimationFrame(frame);
}
function level3FinalCenserFocusPoint(){
 const focus=level3CenserRoot?level3CenserRoot.getWorldPosition(new THREE.Vector3()):new THREE.Vector3(0,1.55,3.45);
 focus.y+=.63;return focus;
}
function level3FinalCenserCameraPose(){
 const focus=level3FinalCenserFocusPoint();
 // A close, almost eye-level view makes the supplied censer substantially larger in frame.
 const closePosition=new THREE.Vector3(focus.x,focus.y+.595,focus.z+2.285);
 const distance=closePosition.distanceTo(focus);
 const horizontalHalf=Math.atan(Math.tan(THREE.MathUtils.degToRad(level3Camera.fov*.5))*level3Camera.aspect);
 // Translate camera and aim point together to keep the censer near the left golden-section line.
 const slide=Math.tan(horizontalHalf)*distance*.34;
 return {position:closePosition.add(new THREE.Vector3(slide,0,0)),target:focus.add(new THREE.Vector3(slide,0,0))};
}

// Prepare the fade materials before the finale. Shared source materials share one clone,
// which avoids cloning and shader invalidation on the first cinematic frame.
function level3PrepareFinalShowcaseFade(){
 if(!level3Root||!level3CenserRoot)return;
 if(level3FinalFadeRecords.length){
  level3FinalFadeRecords.forEach(record=>{
   record.node.material=record.fadeMaterial;
   record.node.visible=record.originalVisible;
   record.node.castShadow=record.originalCastShadow;
   const mats=Array.isArray(record.fadeMaterial)?record.fadeMaterial:[record.fadeMaterial];
   mats.forEach((m,i)=>{if(m){m.opacity=record.baseOpacities[i];m.depthWrite=record.baseDepthWrites[i];}});
  });
  return;
 }
 const materialCache=new Map();
 const cloneOne=material=>{
  if(!material)return material;
  let clone=materialCache.get(material);
  if(!clone){
   clone=material.clone();clone.transparent=true;
   clone.depthWrite=material.depthWrite;
   clone.opacity=Number.isFinite(material.opacity)?material.opacity:1;
   clone.needsUpdate=true;materialCache.set(material,clone);
  }
  return clone;
 };
 level3Root.traverse(node=>{
  if(!node.isMesh)return;
  let ancestor=node,insideCenser=false;
  while(ancestor){if(ancestor===level3CenserRoot){insideCenser=true;break;}ancestor=ancestor.parent;}
  if(insideCenser)return;
  const originalMaterial=node.material;
  const fadeMaterial=Array.isArray(originalMaterial)?originalMaterial.map(cloneOne):cloneOne(originalMaterial);
  const mats=Array.isArray(fadeMaterial)?fadeMaterial:[fadeMaterial];
  level3FinalFadeRecords.push({
   node,originalMaterial,fadeMaterial,originalVisible:node.visible,originalCastShadow:node.castShadow,
   baseOpacities:mats.map((m,i)=>{const original=Array.isArray(originalMaterial)?originalMaterial[i]:originalMaterial;return m?(Number.isFinite(original?.opacity)?original.opacity:1):1;}),
   baseDepthWrites:mats.map((m,i)=>{const original=Array.isArray(originalMaterial)?originalMaterial[i]:originalMaterial;return m?(original?.depthWrite??true):true;})
  });
  node.material=fadeMaterial;
 });
}
function level3SetFinalShowcaseFade(progress){
 const t=THREE.MathUtils.clamp(progress,0,1);
 level3FinalFadeRecords.forEach(record=>{
  const materials=Array.isArray(record.fadeMaterial)?record.fadeMaterial:[record.fadeMaterial];
  materials.forEach((material,index)=>{if(material){material.opacity=record.baseOpacities[index]*(1-t);material.depthWrite=t<.015?record.baseDepthWrites[index]:false;}});
  record.node.castShadow=false;
  if(t>=.999)record.node.visible=false;
 });
}
function level3RestoreFinalShowcaseFade(){
 if(level3FinalFadeRAF){cancelAnimationFrame(level3FinalFadeRAF);level3FinalFadeRAF=0;}
 // Keep the prebuilt clones cached for replay; only restore the original live materials.
 level3FinalFadeRecords.forEach(record=>{
  record.node.material=record.originalMaterial;
  record.node.visible=record.originalVisible;
  record.node.castShadow=record.originalCastShadow;
  const materials=Array.isArray(record.fadeMaterial)?record.fadeMaterial:[record.fadeMaterial];
  materials.forEach((material,index)=>{if(material){material.opacity=record.baseOpacities[index];material.depthWrite=record.baseDepthWrites[index];}});
 });
 if(level3Renderer&&level3Renderer.shadowMap)level3Renderer.shadowMap.needsUpdate=true;
}
function level3FadeSceneToCenserOnly(duration=4200){
 level3PrepareFinalShowcaseFade();
 if(!level3FinalFadeRecords.length)return;
 const started=performance.now();
 const frame=now=>{
  const linear=Math.min(1,(now-started)/duration);
  const eased=level3EaseCinematic(linear);
  level3SetFinalShowcaseFade(eased);
  level3RequestRender();
  if(linear<1)level3FinalFadeRAF=requestAnimationFrame(frame);
  else{level3FinalFadeRAF=0;level3SetFinalShowcaseFade(1);level3RequestRender();}
 };
 level3FinalFadeRAF=requestAnimationFrame(frame);
}
let level3CenserGuideDuckRenderer=null,level3CenserGuideDuckScene=null,level3CenserGuideDuckCamera=null,level3CenserGuideDuckModel=null,level3CenserGuideDuckSource=null,level3CenserGuideDuckRAF=0,level3CenserGuideDuckStart=0;
function level3ShowMissingCustomCenserGuide(error){
 const message='第三关专属引导员模型暂时无法加载，请检查网络后刷新页面。';
 ['level3DuckRitualAvatar'].forEach(hostId=>{
  const host=$(hostId);if(!host)return;
  host.style.position='relative';
  let note=host.querySelector('.l3GuideModelLoadError');
  if(!note){note=document.createElement('div');note.className='l3GuideModelLoadError';host.appendChild(note);}
  note.textContent=message;
  note.title=error&&error.message?String(error.message):'';
  note.style.cssText='position:absolute;inset:0;z-index:4;display:grid;place-items:center;padding:10px;text-align:center;color:#ead8bd;background:rgba(31,24,18,.72);border:1px solid rgba(145,112,75,.45);border-radius:10px;font:600 11px/1.6 Inter,"Microsoft YaHei",sans-serif;';
 });
 const canvas=$('level3CenserGuideDuckCanvas');if(canvas)canvas.style.visibility='hidden';
}
function level3ClearMissingCustomCenserGuide(){
 ['level3DuckRitualAvatar','level3CenserGuideAvatar'].forEach(hostId=>{
  const host=$(hostId);const note=host&&host.querySelector('.l3GuideModelLoadError');if(note)note.remove();
 });
 const canvas=$('level3CenserGuideDuckCanvas');if(canvas)canvas.style.visibility='visible';
}
function level3ResizeCenserGuideDuck(){
 if(!level3CenserGuideDuckRenderer||!level3CenserGuideDuckCamera)return;
 const canvas=$('level3CenserGuideDuckCanvas');if(!canvas)return;
 const width=Math.max(1,canvas.clientWidth||88),height=Math.max(1,canvas.clientHeight||88);
 level3CenserGuideDuckRenderer.setSize(width,height,false);
 level3CenserGuideDuckCamera.aspect=width/height;level3CenserGuideDuckCamera.updateProjectionMatrix();
}
function level3EnsureCenserGuideDuck(){
 const canvas=$('level3CenserGuideDuckCanvas');if(!canvas||!THREE)return false;
 const source=window.level3CustomGuideTemplate||null; // The uploaded Level 3 GLB is the only permitted guide model.
 if(!source){
  if(level3CenserGuideDuckModel&&level3CenserGuideDuckScene)level3CenserGuideDuckScene.remove(level3CenserGuideDuckModel);
  level3CenserGuideDuckModel=null;level3CenserGuideDuckSource=null;
  canvas.style.visibility='hidden';
  level3ShowMissingCustomCenserGuide(window.level3CustomGuideLoadError);
  return false;
 }
 canvas.style.visibility='visible';level3ClearMissingCustomCenserGuide();
 if(!level3CenserGuideDuckRenderer){
  level3CenserGuideDuckScene=new THREE.Scene();
  level3CenserGuideDuckCamera=new THREE.PerspectiveCamera(34,1,.05,40);
  level3CenserGuideDuckScene.add(new THREE.HemisphereLight(0xffe9c8,0x34271c,.78));
  const key=new THREE.DirectionalLight(0xffdfad,.95);key.position.set(-3.2,4.5,4.2);level3CenserGuideDuckScene.add(key);
  const fill=new THREE.DirectionalLight(0x9eb9c5,.34);fill.position.set(3.5,1.5,3);level3CenserGuideDuckScene.add(fill);
  const rim=new THREE.DirectionalLight(0xd3a265,.42);rim.position.set(0,3,-4);level3CenserGuideDuckScene.add(rim);
  level3CenserGuideDuckRenderer=new THREE.WebGLRenderer({canvas,antialias:true,alpha:true,powerPreference:'low-power'});
  level3CenserGuideDuckRenderer.setPixelRatio(Math.min(window.devicePixelRatio||1,window.suisuiMobile?1:1.35));
  level3CenserGuideDuckRenderer.setClearColor(0x000000,0);
  level3CenserGuideDuckRenderer.outputEncoding=THREE.sRGBEncoding;
  level3CenserGuideDuckRenderer.toneMapping=THREE.ACESFilmicToneMapping;
  level3CenserGuideDuckRenderer.toneMappingExposure=.90;
  window.addEventListener('resize',level3ResizeCenserGuideDuck);
 }
 if(!level3CenserGuideDuckModel||source!==level3CenserGuideDuckSource){
  if(level3CenserGuideDuckModel)level3CenserGuideDuckScene.remove(level3CenserGuideDuckModel);
  // Clone only the uploaded Level 3 GLB. Never construct a built-in/procedural duck here.
  level3CenserGuideDuckModel=source.clone(true);
  level3CenserGuideDuckModel.position.set(0,0,0);level3CenserGuideDuckModel.rotation.set(0,Math.PI,0);
  level3CenserGuideDuckModel.traverse(object=>{if(object.isMesh){object.castShadow=false;object.receiveShadow=false;}});
  level3CenserGuideDuckModel.updateMatrixWorld(true);
  let bounds=new THREE.Box3().setFromObject(level3CenserGuideDuckModel);
  const authoredSize=bounds.getSize(new THREE.Vector3());
  const authoredLargest=Math.max(authoredSize.x,authoredSize.y,authoredSize.z);
  // The supplied GLB's lux_root is authored at 0.001 scale. Normalize its actual
  // world-space bounds before fitting the camera, otherwise the guide renders tiny.
  if(authoredLargest>0)level3CenserGuideDuckModel.scale.multiplyScalar(1.30/authoredLargest);
  level3CenserGuideDuckModel.updateMatrixWorld(true);
  bounds=new THREE.Box3().setFromObject(level3CenserGuideDuckModel);
  const center=bounds.getCenter(new THREE.Vector3());level3CenserGuideDuckModel.position.sub(center);level3CenserGuideDuckModel.position.y-=.72; // lower the uploaded guide further in the ritual-guide frame
  level3CenserGuideDuckModel.updateMatrixWorld(true);bounds=new THREE.Box3().setFromObject(level3CenserGuideDuckModel);
  const sphere=bounds.getBoundingSphere(new THREE.Sphere());
  level3CenserGuideDuckScene.add(level3CenserGuideDuckModel);level3CenserGuideDuckSource=source;
  const fov=level3CenserGuideDuckCamera.fov*Math.PI/180;
  const distance=Math.max(1.25,(sphere.radius||.5)/Math.sin(fov*.5)*.86); // bring the camera closer for a modestly larger ritual guide
  level3CenserGuideDuckCamera.position.set(distance*.20,distance*.13,distance*1.02);
  level3CenserGuideDuckCamera.lookAt(0,0,0);level3CenserGuideDuckCamera.near=Math.max(.01,distance/100);level3CenserGuideDuckCamera.far=distance*12;level3CenserGuideDuckCamera.updateProjectionMatrix();
 }
 level3ResizeCenserGuideDuck();
 level3CenserGuideDuckRenderer.render(level3CenserGuideDuckScene,level3CenserGuideDuckCamera);
 return true;
}
function level3AnimateCenserGuideDuck(now){
 const panel=$('level3CenserGuidePanel'),ritualGuide=$('level3DuckRitualGuide');
 const ritualActive=!!ritualGuide&&ritualGuide.classList.contains('show');
 const finaleActive=!!panel&&!panel.hidden&&panel.classList.contains('show');
 const briefingActive=!!$('level3BriefingOverlay')?.classList.contains('show');
 const flightActive=!!$('level3CenserGuideDuckCanvas')?.classList.contains('suisui-guide-in-flight');
 if(!ritualActive&&!finaleActive&&!briefingActive&&!flightActive){level3CenserGuideDuckRAF=0;return;}
 if(level3CenserGuideDuckModel){
  const t=(now-level3CenserGuideDuckStart)*.001;
  level3CenserGuideDuckModel.rotation.y=Math.PI+Math.sin(t*.62)*.18; // face forward after a 180-degree turn
  const speechElapsed=level3DuckSpeechNodStart?((now-level3DuckSpeechNodStart)/1000):-1;
  const speechActive=!!level3DuckSpeechUntil&&Date.now()<level3DuckSpeechUntil;
  const openingNod=speechElapsed>=0&&speechElapsed<.56
   ?Math.sin((speechElapsed/.56)*Math.PI)*.085:0;
  const speakingMotion=speechActive&&speechElapsed>=0
   ?Math.sin(speechElapsed*7.2)*.026:0;
  level3CenserGuideDuckModel.rotation.x=openingNod+speakingMotion;
  level3CenserGuideDuckModel.position.y=-.72+(ritualActive?Math.abs(Math.sin(t*4.2))*.045:Math.sin(t*1.6)*.018);
 }
 if(level3CenserGuideDuckRenderer&&level3CenserGuideDuckScene&&level3CenserGuideDuckCamera)level3CenserGuideDuckRenderer.render(level3CenserGuideDuckScene,level3CenserGuideDuckCamera);
 level3CenserGuideDuckRAF=requestAnimationFrame(level3AnimateCenserGuideDuck);
}
function level3StartCenserGuideDuck(){
 // Always initialize/load the uploaded Level-3 GLB before considering its host.
 // The censer-introduction page is often the first place this canvas is shown;
 // an early host check used to return before the renderer/model existed.
 if(!level3EnsureCenserGuideDuck())return;
 const canvas=$('level3CenserGuideDuckCanvas');
 if(canvas)canvas.style.visibility='visible';
 level3CenserGuideDuckStart=performance.now();
 if(!level3CenserGuideDuckRAF)level3CenserGuideDuckRAF=requestAnimationFrame(level3AnimateCenserGuideDuck);
}
function level3StopCenserGuideDuck(){if(level3CenserGuideDuckRAF)cancelAnimationFrame(level3CenserGuideDuckRAF);level3CenserGuideDuckRAF=0;}
function level3ShowCenserGuide(){
 level3HideRitualDuckGuide();
 const sceneOverlay=$('level3SceneOverlay');
 // Reveal the censer-introduction state before sizing or rendering its GLB canvas.
 if(sceneOverlay){sceneOverlay.classList.remove('l3-environment-only');sceneOverlay.classList.add('censer-finale');}
 const panel=$('level3CenserGuidePanel');
 if(panel){panel.hidden=false;panel.classList.add('show');panel.setAttribute('aria-hidden','false');}
 const stage=$('level3CenserGuideAvatarStage');
 if(stage){stage.style.display='block';stage.style.visibility='visible';stage.setAttribute('aria-hidden','false');}
 const host=$('level3CenserGuideAvatar');
 if(host){host.style.display='block';host.style.visibility='visible';}
 level3MoveCenserDuckCanvasTo('level3CenserGuideAvatar');
 level3FinalShowcaseAnimating=false;level3FinalShowcaseActive=true;
 const hud=$('level3RitualHUD');if(hud)hud.style.display='none';
 const hint=document.querySelector('#level3SceneOverlay .level3SceneHint');if(hint)hint.style.display='none';
 const status=$('level3SceneStatus');if(status)status.style.display='none';
 const primary=$('level3CenserReplay');if(primary)primary.textContent=level3CenserIntroPending?'Experience the Ritual →':'Replay';
 level3Canvas.style.cursor='default';
 // The artifact introduction uses the supplied sprite animation, not the old GLB.
 if(typeof window.refreshLevel3CenserSprite==='function')window.refreshLevel3CenserSprite();
 level3SetNotice('Ceremony complete. Preparing censer…');level3RequestRender();
}
// Cinematic depth-of-field is intentionally disabled: keep the entire Level 3 scene sharp.
async function level3EnsureCinematicDOF(){
 if(level3CinematicDOF){try{level3CinematicDOF.dispose?.();}catch(error){console.warn('Level 3 post-processing cleanup warning.',error);}level3CinematicDOF=null;}
 return false;
}
async function level3RunFinalCenserShowcase(){
 level3HideRitualDuckGuide();
 level3MoveCenserDuckCanvasTo('level3CenserGuideAvatar');
 const sceneOverlay=$('level3SceneOverlay');if(sceneOverlay)sceneOverlay.classList.add('censer-finale');
 if(!level3Camera||!level3Target){level3ShowCenserGuide();return;}
 level3FinalShowcaseAnimating=true;level3FinalShowcaseActive=false;
 const hud=$('level3RitualHUD');if(hud)hud.style.display='none';
 const hint=document.querySelector('#level3SceneOverlay .level3SceneHint');if(hint)hint.style.display='none';
 const status=$('level3SceneStatus');if(status)status.style.display='none';
 if(level3CinematicDOF){try{level3CinematicDOF.dispose?.();}catch(error){console.warn('Level 3 post-processing cleanup warning.',error);}level3CinematicDOF=null;}
 level3CenserOriginalRotationY=level3CenserRoot?level3CenserRoot.rotation.y:0;
 // All courtyard, altar and offering meshes fade away during the camera move; the censer stays fully opaque.
 level3FadeSceneToCenserOnly(4200);
 const focus=level3FinalCenserFocusPoint();
 // First push forward at a low, nearly eye-level angle so the censer fills more of the frame.
 const closePosition=new THREE.Vector3(focus.x,focus.y+.595,focus.z+2.285);
 requestAnimationFrame(()=>level3TweenCameraPose(closePosition,focus,2350,()=>{
  // Then make a longer, gentle lateral move; the quintic curve eases smoothly into the final composition.
  const finalPose=level3FinalCenserCameraPose();
  level3TweenCameraPose(finalPose.position,finalPose.target,1850,level3ShowCenserGuide);
 }));
}
function level3ShowRitualCompletion(){
 level3HideRitualDuckGuide();level3StopMarkerCamera();level3StepInputMode='mouse';level3InputChoicePending=false;level3ChoosingCamera=false;level3SyncInputModeUI();
 const panel=$('level3CenserGuidePanel');if(panel){panel.classList.remove('show');panel.hidden=true;panel.setAttribute('aria-hidden','true');}
 const hud=$('level3RitualHUD');if(hud)hud.style.display='none';
 const hint=document.querySelector('#level3SceneOverlay .level3SceneHint');if(hint)hint.style.display='none';
 const status=$('level3SceneStatus');if(status)status.style.display='none';
 const complete=$('level3RitualComplete');if(complete){complete.classList.add('show');complete.setAttribute('aria-hidden','false');}
 level3Canvas.style.cursor='default';level3SetNotice('All eight ritual stages are complete.');level3RequestRender();
}
function level3RunWithdrawal(){
 if(level3RitualBusy||level3RitualStep!==7)return;level3RitualBusy=true;level3UpdateRitualUI();
 // Keep every offering model visible at the position reached during its ritual step.
 // The final shot is an artifact presentation, not an altar-clearing disappearance.
 const start=level3Emperor?level3Emperor.position.z:8.0,begin=performance.now(),duration=2700,target=11.7;
 const frame=now=>{const t=Math.min(1,(now-begin)/duration),e=t*t*(3-2*t);if(level3Emperor){level3Emperor.position.z=start+(target-start)*e;level3Emperor.rotation.y=0;}level3RequestRender();if(t<1)requestAnimationFrame(frame);else{level3RitualBusy=false;level3RitualStep=8;completeAdventureLevel(3);level3ShowRitualCompletion();}};requestAnimationFrame(frame);
}
function level3RunPrimaryAction(){if(level3RitualStep===0)level3RunProcession();else if(level3RitualStep===5)level3RunBow();else if(level3RitualStep===6)level3RunBurnPrayer();else if(level3RitualStep===7)level3RunWithdrawal();}
function level3ApplyMarker(id){
 if(level3RitualBusy||level3OfferingActionBusy||!level3CanUseInput('marker'))return false;
 const expected=level3CurrentExpectedMarker();
 if(expected===null){level3SetNotice('No marker needed. Follow the prompt.');return false;}
 if(id!==expected){
  level3SetMarkerStatus('Wrong order. Need ID '+(expected+2)+'.','warning');
  level3SetNotice('Marker ID'+(id+2)+' is out of order. Complete Marker ID '+(expected+2)+' first.');
  level3ShowRitualDuckGuide('wrong',expected);
  window.level3DuckSpriteScanFeedback?.('wrong',{
   step:level3RitualStep, scannedId:id+2, expectedId:expected+2,
   target:level3CurrentClickTargetKey()
  });
  return false;
 }
 level3ShowRitualDuckGuide('accepted',id);
 if(id===1)level3PlayCeremonialCue('welcome');
 // One camera entry performs ONE offering action. The duck's success line and
 // green-check pose begin only after the selected offering has landed.
 const sequences={1:['incense'],2:['jade','silk'],3:['meat','grain'],4:['cup1','cup2','cup3']};
 const sequence=sequences[id];if(!sequence)return false;
 const key=sequence.find(itemKey=>{
  const item=level3RitualItems[itemKey];
  return item&&!item.userData.l3Placed&&!item.userData.l3Moving;
 });
 if(!key){level3CheckInteractionComplete();return false;}
 const ritualStepAtSelection=level3RitualStep;
 level3PlaceOfferingWithCloseup(key,300,()=>{
  const remaining=sequence.some(itemKey=>!level3RitualItems[itemKey]?.userData.l3Placed);
  if(remaining){
   level3SetMarkerStatus('ID'+(id+2)+' scanned once. Remove it, then re-enter to place the next item.','accepted');
   level3SetNotice('Move ID '+(id+2)+' completely out of the camera, then show it again for the next offering.');
  }else{
   level3SetMarkerStatus('ID'+(id+2)+' offering set complete.','accepted');
  }
  level3CheckInteractionComplete();
 },()=>{
  const message=level3DuckSuccessSpeech(key,ritualStepAtSelection,'marker');
  window.level3DuckSpriteScanFeedback?.('correct',{
   step:ritualStepAtSelection, scannedId:id+2, expectedId:id+2,
   target:key, input:'marker', message
  });
 });
 return true;
}
function level3SetMarkerStatus(message,state){
 const n=$('level3MarkerStatus');if(!n)return;
 const inferred=state||(/camera could not start|camera unavailable|tracking error/i.test(message)?'error':/wrong marker|out of order|expected id/i.test(message)?'warning':/accepted|complete|placed/i.test(message)?'accepted':/detected|found/i.test(message)?'detected':/loading/i.test(message)?'loading':/camera on|no valid marker|search/i.test(message)?'searching':'off');
 let statusText=n.querySelector('.l3MarkerStatusText');
 if(!statusText){n.textContent='';statusText=document.createElement('span');statusText.className='l3MarkerStatusText';n.appendChild(statusText);}
 statusText.textContent=message;
 n.classList.remove('is-off','is-loading','is-searching','is-detected','is-accepted','is-warning','is-error');
 n.classList.add('is-'+inferred);
}
function level3MirrorMarkerCode(code){
 // Reflect each row of the 5x5 marker data horizontally. The black outer border
 // is unchanged. This keeps the dictionary aligned with the mirrored camera feed.
 let mirrored=0;
 for(let row=0;row<5;row++)for(let col=0;col<5;col++){
  const bit=(code>>(24-(row*5+col)))&1;
  mirrored|=bit<<(24-(row*5+(4-col)));
 }
 return mirrored>>>0;
}
function level3RegisterMarkerDictionary(){
 if(!window.AR||!window.AR.DICTIONARIES)return false;
 // js-aruco2 expects hexadecimal strings, not Numbers. Register horizontally
 // mirrored codewords because the Level 3 recognition image is mirrored too.
 const codeList=LEVEL3_MARKER_CODES.map(code=>'0x'+level3MirrorMarkerCode(code).toString(16)+'UL');
 window.AR.DICTIONARIES.SUISUI_RITUAL={nBits:25,tau:2,codeList};return true;
}
async function level3StartMarkerCamera(){
 if(!level3IsOfferingModeStage()||level3InputChoicePending||level3StepInputMode!=='marker')return false;
 if(level3MarkerCameraActive){level3StopMarkerCamera();return false;}
 level3PrimeCeremonialAudio();
 if(!navigator.mediaDevices?.getUserMedia){level3SetMarkerStatus('Camera unavailable. Use HTTPS.','error');return false;}
 try{
  level3SetMarkerStatus('Starting…','loading');
  const ok=await ensureMarkerLibraries();if(!ok||!window.AR||!window.CV)throw new Error('The visual marker library could not be loaded.');
  registerDictionary();if(!level3RegisterMarkerDictionary())throw new Error('The ritual marker dictionary could not be registered.');level3MarkerDetector=new window.AR.Detector({dictionaryName:'SUISUI_RITUAL',maxHammingDistance:3});
  level3MarkerStream=await navigator.mediaDevices.getUserMedia({video:{width:{ideal:400,max:640},height:{ideal:300,max:480},frameRate:{ideal:24,max:30},facingMode:{ideal:'user'}},audio:false});
  const video=$('level3MarkerVideo');video.srcObject=level3MarkerStream;await video.play();
  level3MarkerCameraActive=true;level3MarkerLastId=-1;level3MarkerStableFrames=0;level3MarkerLastActionAt=0;level3MarkerLastMessageAt=0;level3MarkerRequireRemoval=false;level3MarkerRejectedId=-1;level3MarkerAbsentSince=0;
  $('level3CameraPlaceholder').style.display='none';$('level3MarkerDot')?.classList.add('live');if($('level3MarkerCameraBtn'))$('level3MarkerCameraBtn').textContent='Stop Camera';
  level3SetMarkerStatus('Ready. Show marker.','searching');level3MarkerRAF=requestAnimationFrame(level3MarkerLoop);return true;
 }catch(error){
  console.error('Level 3 marker camera failed:',error);
  level3StopMarkerCamera();
  const issue=String(error?.name||'');
  const failure=issue==='NotAllowedError'||issue==='PermissionDeniedError'?'Camera permission denied. Allow access in browser settings.':
    issue==='NotFoundError'||issue==='DevicesNotFoundError'?'No camera found. Connect a camera.':
    issue==='NotReadableError'||issue==='TrackStartError'?'Camera in use. Close other camera apps.':
    issue==='SecurityError'||issue==='TypeError'?'Camera blocked. Open this game via HTTPS or localhost.':
    /marker library|dictionary|visual marker/i.test(String(error?.message||''))?'Recognition library unavailable. Check network.':
    'Camera could not start. Check camera permissions.';
  level3MarkerLastStartError=failure;
  level3SetMarkerStatus(failure,'error');return false;
 }
}
function level3StopMarkerCamera(){
 level3MarkerCameraActive=false;level3MarkerRequireRemoval=false;level3MarkerRejectedId=-1;level3MarkerAbsentSince=0;if(level3MarkerRAF)cancelAnimationFrame(level3MarkerRAF);level3MarkerRAF=0;
 if(level3MarkerStream){level3MarkerStream.getTracks().forEach(t=>t.stop());level3MarkerStream=null;}
 const video=$('level3MarkerVideo');if(video)video.srcObject=null;
 const overlay=$('level3MarkerOverlay');if(overlay){const octx=overlay.getContext('2d');octx.clearRect(0,0,overlay.width,overlay.height);}
 const place=$('level3CameraPlaceholder');if(place)place.style.display='grid';$('level3MarkerDot')?.classList.remove('live');if($('level3MarkerCameraBtn'))$('level3MarkerCameraBtn').textContent='Start Camera';
 level3SetMarkerStatus('Camera off','off');
}
function level3DrawMarkerOverlay(markers,selected,expected,now){
 const overlay=$('level3MarkerOverlay');if(!overlay)return;
 const ctx=overlay.getContext('2d');if(!ctx)return;
 const w=overlay.width,h=overlay.height;ctx.clearRect(0,0,w,h);ctx.save();
 ctx.lineJoin='round';ctx.lineCap='round';
 const valid=(markers||[]).filter(m=>Number.isInteger(Number(m.id))&&Number(m.id)>=0&&Number(m.id)<LEVEL3_MARKER_CODES.length);
 if(!valid.length){
  // A large four-corner guide and animated scan line make it obvious that the
  // camera is actively searching even before a marker has been decoded.
  const x0=72,y0=37,x1=328,y1=263,len=28;
  ctx.strokeStyle='rgba(255,213,139,.92)';ctx.lineWidth=4;ctx.shadowColor='rgba(244,185,91,.55)';ctx.shadowBlur=10;
  [[x0,y0,1,1],[x1,y0,-1,1],[x0,y1,1,-1],[x1,y1,-1,-1]].forEach(([x,y,sx,sy])=>{ctx.beginPath();ctx.moveTo(x+sx*len,y);ctx.lineTo(x,y);ctx.lineTo(x,y+sy*len);ctx.stroke();});
  ctx.shadowBlur=0;const scanY=y0+((now%1800)/1800)*(y1-y0);
  const grad=ctx.createLinearGradient(x0,scanY,x1,scanY);grad.addColorStop(0,'rgba(255,205,110,0)');grad.addColorStop(.5,'rgba(255,218,145,.95)');grad.addColorStop(1,'rgba(255,205,110,0)');
  ctx.strokeStyle=grad;ctx.lineWidth=3;ctx.beginPath();ctx.moveTo(x0,scanY);ctx.lineTo(x1,scanY);ctx.stroke();
  ctx.fillStyle='rgba(18,23,20,.78)';ctx.fillRect(82,231,236,25);ctx.fillStyle='#ffe5b0';ctx.font='bold 12px Inter,Arial,sans-serif';ctx.textAlign='center';ctx.textBaseline='middle';ctx.fillText('SEARCHING · '+(expected===null?'ID3–ID6':'ID'+(expected+2)),200,244);
  ctx.restore();return;
 }
 valid.forEach(m=>{
  const corners=m.corners||m.vertices;if(!Array.isArray(corners)||corners.length<4)return;
  const id=Number(m.id)+1,isExpected=expected!==null&&id===expected,isSelected=m===selected;
  const color=isSelected?(expected===null?'#70d8f0':isExpected?'#63ff9d':'#ffbf62'):(expected===null?'rgba(112,216,240,.68)':isExpected?'rgba(111,235,158,.72)':'rgba(255,205,120,.58)');
  ctx.strokeStyle=color;ctx.lineWidth=isSelected?5:3;ctx.shadowColor=color;ctx.shadowBlur=isSelected?15:7;
  ctx.beginPath();ctx.moveTo(corners[0].x,corners[0].y);for(let i=1;i<corners.length;i++)ctx.lineTo(corners[i].x,corners[i].y);ctx.closePath();ctx.stroke();ctx.shadowBlur=0;
  corners.forEach(pt=>{ctx.beginPath();ctx.arc(pt.x,pt.y,isSelected?5:3,0,Math.PI*2);ctx.fillStyle=color;ctx.fill();});
  const xs=corners.map(p=>p.x),ys=corners.map(p=>p.y),lx=Math.max(4,Math.min(...xs)),ly=Math.max(4,Math.min(...ys)-29),label='ID'+(id+2)+(isSelected?(expected===null?'  ·  CAMERA IDLE':isExpected?'  ·  MATCH':'  ·  NEXT '+(expected+2)):'');
  ctx.font='bold 12px Inter,Arial,sans-serif';const tw=ctx.measureText(label).width,boxW=Math.min(190,tw+18);ctx.fillStyle=isSelected?(isExpected?'rgba(20,112,62,.94)':'rgba(143,82,25,.96)'):'rgba(28,37,30,.88)';ctx.fillRect(lx,ly,boxW,23);
  ctx.fillStyle='#fff8e9';ctx.textAlign='left';ctx.textBaseline='middle';ctx.fillText(label,lx+9,ly+11.5);
 });
 // Keep the detected state legible even when the marker is near the frame edge.
 if(selected){const id=Number(selected.id)+1,ok=expected!==null&&id===expected,neutral=expected===null;ctx.fillStyle=neutral?'rgba(30,91,111,.92)':ok?'rgba(20,112,62,.92)':'rgba(143,82,25,.94)';ctx.fillRect(8,8,142,31);ctx.fillStyle='#fff8e9';ctx.font='900 16px Inter,Arial,sans-serif';ctx.textAlign='left';ctx.textBaseline='middle';ctx.fillText('ID'+(id+2)+(neutral?'  ·':ok?'  ✓':'  !'),18,24);}
 ctx.restore();
}
function level3MarkerLoop(now){
 if(!level3MarkerCameraActive)return;
 // Camera lifecycle must not depend on the transient `level3ChoosingCamera`
 // flag: it remains true briefly after video.play(), while the first RAF runs.
 // Otherwise the freshly opened camera immediately stops and cannot reliably
 // be reopened from the current mode-selection flow.
 if(currentLevel!==3||!level3IsOfferingModeStage()||
    level3StepInputMode!=='marker'||level3InputChoicePending){
  level3StopMarkerCamera();return;
 }
 level3MarkerRAF=requestAnimationFrame(level3MarkerLoop);
 // Keep the preview alive while a mode choice is finishing or an offering
 // animation is in flight, but do not count marker detections until ready.
 if(level3ChoosingCamera||level3RitualBusy||level3OfferingActionBusy)return;
 const video=$('level3MarkerVideo'),canvas=$('level3MarkerCanvas');if(!video||video.readyState<2||!level3MarkerDetector||!canvas)return;
 try{
  // Mirror the detector input exactly as the visible preview; overlay polygons
  // use these same pixel coordinates, so they align with the mirrored camera.
  const ctx=canvas.getContext('2d',{willReadFrequently:true});
  ctx.clearRect(0,0,400,300);ctx.save();ctx.translate(400,0);ctx.scale(-1,1);ctx.drawImage(video,0,0,400,300);ctx.restore();
  const markers=level3MarkerDetector.detect(ctx.getImageData(0,0,400,300));
  const validMarkers=markers.filter(candidate=>{
   const index=Number(candidate.id);return Number.isInteger(index)&&index>=0&&index<LEVEL3_MARKER_CODES.length;
  });
  const expected=level3CurrentExpectedMarker();
  const marker=validMarkers.find(candidate=>Number(candidate.id)+1===expected)||validMarkers[0]||null;
  const displayExpected=level3MarkerRequireRemoval&&level3MarkerRejectedId<0&&marker?Number(marker.id)+1:expected;
  level3DrawMarkerOverlay(validMarkers,marker,displayExpected,now);
  if(!marker){
   level3MarkerLastId=-1;level3MarkerStableFrames=0;
   if(level3MarkerRequireRemoval){
    // Do not re-arm on a single missed detector frame. The marker must remain
    // completely absent for a sustained interval, preventing jitter/flicker
    // from counting the same physical presentation twice.
    if(!level3MarkerAbsentSince)level3MarkerAbsentSince=now;
    const absentFor=now-level3MarkerAbsentSince;
    if(absentFor>=LEVEL3_MARKER_REARM_ABSENCE_MS&&!level3OfferingActionBusy&&!level3RitualBusy){
     level3MarkerRequireRemoval=false;level3MarkerRejectedId=-1;level3MarkerAbsentSince=0;
     if(now-level3MarkerLastMessageAt>500){
      level3SetMarkerStatus('Marker removed. Ready for the next scan. Show ID '+(expected==null?'3–6':expected+2)+' again.','searching');
      level3MarkerLastMessageAt=now;
     }
    }else if(now-level3MarkerLastMessageAt>500){
     level3SetMarkerStatus(absentFor>=LEVEL3_MARKER_REARM_ABSENCE_MS?'Offering in progress. Keep the marker out of view.':'Marker leaving view… keep it out to re-scan.','accepted');
     level3MarkerLastMessageAt=now;
    }
   }else if(now-level3MarkerLastMessageAt>850){
    level3SetMarkerStatus('Searching… Show full marker.','searching');
    level3MarkerLastMessageAt=now;
   }
   return;
  }
  const decodedIndex=Number(marker.id),id=decodedIndex+1;
  if(level3MarkerRequireRemoval){
   // Any visible code keeps the scan locked, including a different ID. It must
   // fully leave the camera before another code can be accepted.
   level3MarkerAbsentSince=0;
   if(level3MarkerRejectedId===id)level3SetMarkerStatus('Wrong ID'+(id+2)+'. Remove it, then show ID '+(expected+2)+'.','warning');
   else level3SetMarkerStatus('ID'+(id+2)+' already scanned. Remove it from view.','accepted');
   return;
  }
  level3MarkerAbsentSince=0;
  if(expected===null){
   level3MarkerLastId=id;level3MarkerStableFrames=0;
   level3SetMarkerStatus('ID'+(id+2)+' detected. Follow prompt.','detected');
   return;
  }
  if(id===level3MarkerLastId)level3MarkerStableFrames++;else{level3MarkerLastId=id;level3MarkerStableFrames=1;}
  const matches=id===expected;
  level3SetMarkerStatus(matches?'ID'+(id+2)+' detected. Hold still.':'Need ID'+(expected+2)+'.',matches?'detected':'warning');
  if(level3MarkerStableFrames>=3&&!level3MarkerRequireRemoval&&now-level3MarkerLastActionAt>350){
   level3MarkerLastActionAt=now;level3MarkerStableFrames=0;level3MarkerRequireRemoval=true;level3MarkerAbsentSince=0;
   if(!matches){level3MarkerRejectedId=id;level3SetMarkerStatus('Wrong order. Need ID '+(expected+2)+'.','warning');level3ApplyMarker(id);}
   else{level3MarkerRejectedId=-1;level3SetMarkerStatus('ID'+(id+2)+' confirmed.','accepted');level3ApplyMarker(id);}
  }
 }catch(error){console.warn('Level 3 marker detection error:',error);level3SetMarkerStatus('Tracking error. Improve light.','error');}
}
function level3DownloadMarkerCards(){
 const w=1800,h=2400,canvas=document.createElement('canvas');canvas.width=w;canvas.height=h;const ctx=canvas.getContext('2d');
 ctx.fillStyle='#f7f3e9';ctx.fillRect(0,0,w,h);ctx.fillStyle='#272720';ctx.textAlign='center';ctx.font='bold 48px Arial';ctx.fillText('SUI SUI DUCK · ROYAL RITUAL MARKER CARDS',w/2,88);ctx.font='24px Arial';ctx.fillStyle='#625944';ctx.fillText('Print at 100% · Keep the black outer border visible',w/2,132);
 const labels=['ID3 · WELCOME THE SPIRITS / INCENSE','ID4 · JADE AND SILK','ID5 · SACRIFICIAL OFFERINGS','ID6 · THREE LIBATIONS'];
 const cardW=780,cardH=970,cell=88,markerSize=cell*7,positions=[[90,190],[930,190],[90,1220],[930,1220]];
 LEVEL3_MARKER_CODES.forEach((code,id)=>{
  const [x,y]=positions[id];ctx.fillStyle='#fffdf7';ctx.fillRect(x,y,cardW,cardH);
  ctx.strokeStyle='#b49b6e';ctx.lineWidth=5;ctx.strokeRect(x,y,cardW,cardH);
  ctx.fillStyle='#332c21';ctx.font='bold 34px Arial';ctx.textAlign='center';ctx.fillText(labels[id],x+cardW/2,y+78);
  const ox=x+(cardW-markerSize)/2,oy=y+130;
  // A proper ArUco marker has a solid BLACK, unused one-cell border around
  // the 5x5 data field. The previous generator accidentally printed it white.
  ctx.fillStyle='#ffffff';ctx.fillRect(ox-24,oy-24,markerSize+48,markerSize+48);
  for(let r=0;r<7;r++)for(let c=0;c<7;c++){
   let fill='#080808';
   if(r>0&&r<6&&c>0&&c<6){const index=(r-1)*5+(c-1),bit=(code>>(24-index))&1;fill=bit?'#ffffff':'#080808';}
   ctx.fillStyle=fill;ctx.fillRect(ox+c*cell,oy+r*cell,cell,cell);
  }
  ctx.strokeStyle='#080808';ctx.lineWidth=7;ctx.strokeRect(ox,oy,markerSize,markerSize);
  ctx.fillStyle='#5d5038';ctx.font='24px Arial';ctx.fillText(id===0?'Place incense in the censer':id===1?'Present jade and silk':id===2?'Place meat and grain':'Offer three cups of wine',x+cardW/2,oy+markerSize+76);
  ctx.font='18px Arial';ctx.fillText('SUI SUI DUCK · MARKER '+(id+3),x+cardW/2,oy+markerSize+115);
 });
 const a=document.createElement('a');a.href=canvas.toDataURL('image/png');a.download='suisui-royal-ritual-marker-cards.png';a.click();
}
function level3ResetRitualProgress(showStepGuide=true){
 // Play the safety-and-order warning before opening Step 1, never during the censer cinematic.
 if(level3RitualCautionTimer)clearTimeout(level3RitualCautionTimer);
 level3RitualCautionTimer=0;
 level3RitualCautionActive=!!showStepGuide;
 level3OfferingShotToken++;if(level3OfferingShotTimer){clearTimeout(level3OfferingShotTimer);level3OfferingShotTimer=0;}level3OfferingActionBusy=false;
 level3CenserIntroPending=false;
 $('level3SceneOverlay')?.classList.remove('censer-finale');
 level3StopMarkerCamera();if(level3ShowcaseRAF)cancelAnimationFrame(level3ShowcaseRAF);level3ShowcaseRAF=0;level3RestoreFinalShowcaseFade();level3FinalShowcaseAnimating=false;level3FinalShowcaseActive=false;level3StopCenserGuideDuck();
 if(level3CenserRoot)level3CenserRoot.rotation.y=level3CenserOriginalRotationY;
 level3Canvas.style.cursor='crosshair';
 level3RitualStep=0;level3RitualBusy=false;level3ClickHintDismissedToken=null;
 level3StepInputMode='mouse';level3InputChoicePending=false;level3ChoosingCamera=false;level3SyncInputModeUI();
 if(level3EmperorFadeRAF){cancelAnimationFrame(level3EmperorFadeRAF);level3EmperorFadeRAF=0;}
 if(level3Emperor)level3ApplyEmperorOpacity(1,level3PrepareEmperorFadeMaterials());
 Object.values(level3RitualItems).forEach(item=>{if(item.userData.l3Home)item.position.copy(item.userData.l3Home);item.rotation.set(0,0,0);item.visible=true;item.userData.l3Moving=false;item.userData.l3Placed=false;});
 if(level3IncenseSticks)level3IncenseSticks.visible=true;
 if(level3IncenseHolder)level3IncenseHolder.visible=true;
 if(level3CenserSmoke)level3CenserSmoke.visible=false;
 level3ApplyIncenseBurnState();if(level3PrayerFlame){level3PrayerFlame.visible=false;level3PrayerFlame.scale.set(1,1,1);}if(level3PrayerScroll){level3PrayerScroll.visible=true;level3PrayerScroll.scale.setScalar(1);level3PrayerScroll.position.set(0,1.10,6.0);}if(level3PaperOfferings){level3PaperOfferings.visible=true;level3PaperOfferings.scale.setScalar(1);level3PaperOfferings.position.set(0,1.10,6.0);}
 if(level3Emperor){level3Emperor.position.set(0,.05,11.6);level3Emperor.rotation.set(0,Math.PI,0);}
 level3CourtOfficials.forEach(p=>{p.rotation.x=0;p.position.y=.05;});
 const hud=$('level3RitualHUD');if(hud)hud.style.display='';const hint=document.querySelector('#level3SceneOverlay .level3SceneHint');if(hint)hint.style.display='';const status=$('level3SceneStatus');if(status)status.style.display='';
 if(level3CinematicDOF){level3CinematicDOF.dispose();level3CinematicDOF=null;}
 const panel=$('level3CenserGuidePanel');if(panel){panel.classList.remove('show');panel.hidden=true;panel.setAttribute('aria-hidden','true');}
 $('level3RitualComplete')?.classList.remove('show');$('level3RitualComplete')?.setAttribute('aria-hidden','true');level3SetCamera();level3UpdateRitualUI();
 if(showStepGuide){
  level3ShowRitualDuckGuide('step',0);
  level3RitualCautionTimer=window.setTimeout(()=>{
   level3RitualCautionTimer=0;
   if(!level3RitualCautionActive)return;
   level3RitualCautionActive=false;
   if(currentLevel===3&&level3RitualStep===0&&$('level3SceneOverlay')?.classList.contains('show')){
    level3UpdateRitualUI(); // Replace the opening reminder with the Step 1 instructions.
    level3UpdateOfferingHighlights();
    level3RequestRender();
   }
  },3200); // Keep the opening reminder on screen for at least three seconds.
 }else level3HideRitualDuckGuide();
 level3RequestRender();
}
// The emperor starts close to the lower edge of the fixed courtyard camera.
// On narrow screens or with the opening shot, the actual body meshes occupy only
// a small, partially clipped area, so a strict triangle raycast is hard to hit.
// Use a deliberately modest screen-space capsule around ONLY the emperor and
// the glowing marker, without changing his pose, world position, or the camera.
function level3EmperorScreenHit(clientX,clientY,rect){
 if(!THREE||!level3Camera||!level3Emperor||!level3Emperor.visible||!rect?.width||!rect?.height)return false;
 level3Emperor.updateMatrixWorld(true);
 level3Camera.updateMatrixWorld(true);
 const project=(x,y,z)=>{
  const v=level3Emperor.localToWorld(new THREE.Vector3(x,y,z)).project(level3Camera);
  return {x:rect.left+(v.x+1)*rect.width*.5,y:rect.top+(1-v.y)*rect.height*.5,z:v.z};
 };
 const foot=project(0,.34,0),head=project(0,2.12,0),side=project(.60,1.15,0),center=project(0,1.15,0);
 if([foot,head,center].some(p=>!Number.isFinite(p.x)||!Number.isFinite(p.y)||p.z>1||p.z< -1))return false;
 // Allow a minimum comfortable hit radius around the visible body, but cap it
 // so an unrelated part of the ritual scene cannot activate the procession.
 const radius=Math.max(32,Math.min(82,Math.abs(side.x-center.x)*1.35));
 const ax=head.x,ay=head.y,bx=foot.x,by=foot.y;
 const dx=bx-ax,dy=by-ay,len2=dx*dx+dy*dy;
 const t=len2?Math.max(0,Math.min(1,((clientX-ax)*dx+(clientY-ay)*dy)/len2)):0;
 const nearX=ax+t*dx,nearY=ay+t*dy;
 if(Math.hypot(clientX-nearX,clientY-nearY)<=radius)return true;
 // The above-head gold marker is also an intentional way to start the step.
 const marker=project(0,3.25,0);
 return marker.z>=-1&&marker.z<=1&&Math.hypot(clientX-marker.x,clientY-marker.y)<=Math.max(36,Math.min(65,radius));
}
function level3HandleScenePointer(event){
 if(!level3Camera||!level3Scene||!level3IsClickStageReady()||level3RitualBusy||level3OfferingActionBusy||!level3CanUseInput('mouse'))return;
 const rect=$('level3SceneCanvas').getBoundingClientRect();if(!rect.width||!rect.height)return;
 if(!level3MouseRaycaster){level3MouseRaycaster=new THREE.Raycaster();level3MouseNDC=new THREE.Vector2();}
 level3MouseNDC.set(((event.clientX-rect.left)/rect.width)*2-1,-((event.clientY-rect.top)/rect.height)*2+1);
 level3MouseRaycaster.setFromCamera(level3MouseNDC,level3Camera);
 const key=level3CurrentClickTargetKey(),target=level3CurrentClickObject(key);
 if(!key||!target||!target.visible)return;
 // Raycast the single glowing object, never a hidden button or a previous step's offering.
 // This keeps the emperor and small prayer scroll reliably selectable in the 3D scene.
 if(level3MouseRaycaster.intersectObject(target,true).length ||
    (key==='emperor' && level3EmperorScreenHit(event.clientX,event.clientY,rect))){
  if(key==='emperor'||key==='prayer'){
   level3DismissClickHint(key);level3RunPrimaryAction();
  }else if(level3SelectRitualItem(key,'mouse')){
   level3DismissClickHint(key);
  }
  return;
 }
 // A wrong offering cannot advance the ceremony.
 const hits=level3MouseRaycaster.intersectObject(level3Root,true);
 for(const hit of hits){let node=hit.object;
  while(node&&node!==level3Root&&!node.userData.l3InteractionKey)node=node.parent;
  if(node&&node.userData.l3InteractionKey&&node.userData.l3InteractionKey!==key){
   level3SetNotice('Follow the glowing object: '+(LEVEL3_TARGET_NAMES[key]||'next item')+'.');return;
  }
 }
}
$('level3ChooseMouse')?.addEventListener('click',()=>level3ChooseStepInput('mouse'));
$('level3ChooseCamera')?.addEventListener('click',()=>level3ChooseStepInput('marker'));
$('level3ChangeModeBtn')?.addEventListener('click',level3ReopenInputChoice);
$('level3MarkerCameraBtn')?.addEventListener('click',level3StartMarkerCamera);
$('level3MarkerDownloadBtn')?.addEventListener('click',level3DownloadMarkerCards);
$('level3DownloadMarkersDock')?.addEventListener('click',level3DownloadMarkerCards);
$('level3StepAction')?.addEventListener('click',level3RunPrimaryAction);
$('level3ReplayRitual')?.addEventListener('click',()=>level3ResetRitualProgress());
$('level3ReturnLevels')?.addEventListener('click',leaveLevel3);
$('level3CenserReplay')?.addEventListener('click',()=>{level3CenserIntroPending=false;level3ResetRitualProgress(true);});
function level3SetCamera(){
 if(!level3Camera||!level3Renderer||!level3Target)return;
 if(level3FinalShowcaseAnimating){level3RequestRender();return;}
 if(level3FinalShowcaseActive){const pose=level3FinalCenserCameraPose();level3Camera.position.copy(pose.position);level3Target.copy(pose.target);level3Camera.lookAt(level3Target);level3RequestRender();return;}
 // Default fixed courtyard viewpoint before the final censer presentation.
 level3Camera.position.set(0,6.90,19.972);
 level3Target.set(0,3.1,0);
 level3Camera.lookAt(level3Target);level3RequestRender();
}
function level3Resize(){
 if(!level3Renderer||!level3Camera)return;
 const wrap=$('level3SceneCanvasWrap'),w=Math.max(1,wrap.clientWidth),h=Math.max(1,wrap.clientHeight);
 level3Renderer.setPixelRatio(Math.min(window.devicePixelRatio||1,window.suisuiMobile?1.1:1.85));level3Renderer.setSize(w,h,false);level3Camera.aspect=w/h;
 if(level3CinematicDOF)level3CinematicDOF.setSize(w,h);
 const baseFov=44,referenceAspect=16/10;
 level3Camera.fov=level3Camera.aspect<referenceAspect?Math.min(window.suisuiMobile?115:76,2*Math.atan(Math.tan(THREE.MathUtils.degToRad(baseFov)*.5)*(referenceAspect/Math.max(window.suisuiMobile?.35:.72,level3Camera.aspect)))*180/Math.PI):baseFov;
 level3Camera.updateProjectionMatrix();level3SetCamera();
}
function level3Frame(){
 level3RAF=0;if(!$('level3SceneOverlay')?.classList.contains('show'))return;
 if(level3Renderer&&level3Scene&&level3Camera){
  if(level3CinematicDOF&&(level3FinalShowcaseAnimating||level3FinalShowcaseActive))level3CinematicDOF.render(level3FinalCenserFocusPoint());
  else level3Renderer.render(level3Scene,level3Camera);
 }
}
function level3RequestRender(){
 if(!$('level3SceneOverlay')?.classList.contains('show'))return;
 if(!level3RAF)level3RAF=requestAnimationFrame(level3Frame);
}
function level3CaptureCover(){
 if(!level3Renderer||!level3Scene||!level3Camera||!THREE)return null;
 const image=$('levelCoverImage3');if(!image)return null;
 const oldSize=level3Renderer.getSize(new THREE.Vector2()),oldPixelRatio=level3Renderer.getPixelRatio(),oldAspect=level3Camera.aspect;
 const oldPosition=level3Camera.position.clone(),oldQuaternion=level3Camera.quaternion.clone();
 const previewW=640,previewH=360;
 try{
  level3Renderer.setPixelRatio(1);level3Renderer.setSize(previewW,previewH,false);level3Camera.aspect=previewW/previewH;level3Camera.updateProjectionMatrix();
  const target=new THREE.Vector3(0,3.1,0);
  level3Camera.position.set(0,6.90,19.972);level3Camera.lookAt(target);
  level3Renderer.render(level3Scene,level3Camera);
  const data=level3Renderer.domElement.toDataURL('image/jpeg',.86);
  if(!data?.startsWith('data:image/jpeg'))throw new Error('The original Three.js courtyard thumbnail could not be encoded');
  saveLevelCoverSnapshot(3,data);
  image.onload=()=>{image.classList.add('ready');const fallback=image.parentElement?.querySelector('.levelCoverFallback');if(fallback)fallback.style.display='none';};
  image.onerror=()=>{image.classList.remove('ready');};image.src=data;
  if(image.complete&&image.naturalWidth>0){image.classList.add('ready');const fallback=image.parentElement?.querySelector('.levelCoverFallback');if(fallback)fallback.style.display='none';}
  return data;
 }catch(error){console.warn('Could not capture the original Level 3 scene cover:',error);return null;}
 finally{
  level3Camera.position.copy(oldPosition);level3Camera.quaternion.copy(oldQuaternion);level3Camera.aspect=oldAspect;level3Camera.updateProjectionMatrix();
  level3Renderer.setPixelRatio(oldPixelRatio);level3Renderer.setSize(oldSize.x,oldSize.y,false);
 }
}
function createLevel3DaylightEnvironment(targetRenderer){
 if(!THREE.PMREMGenerator||!targetRenderer)return null;
 let texture=null,pmrem=null;
 try{
  const canvas=document.createElement('canvas');canvas.width=1024;canvas.height=512;
  const ctx=canvas.getContext('2d');
  const sky=ctx.createLinearGradient(0,0,0,512);
  sky.addColorStop(0,'#78a9cf');sky.addColorStop(.25,'#a9cbe0');sky.addColorStop(.52,'#d8e3dc');sky.addColorStop(.74,'#f2d8b0');sky.addColorStop(1,'#d8b58c');
  ctx.fillStyle=sky;ctx.fillRect(0,0,1024,512);
  // Broad, soft cloud banks and a warm sun disk create believable outdoor highlights.
  for(const cloud of [{x:210,y:150,rx:185,ry:48,a:.20},{x:560,y:112,rx:220,ry:54,a:.14},{x:850,y:205,rx:170,ry:42,a:.18}]){
   const glow=ctx.createRadialGradient(cloud.x,cloud.y,8,cloud.x,cloud.y,cloud.rx);
   glow.addColorStop(0,`rgba(255,255,245,${cloud.a})`);glow.addColorStop(.55,`rgba(255,250,235,${cloud.a*.48})`);glow.addColorStop(1,'rgba(255,255,255,0)');
   ctx.fillStyle=glow;ctx.beginPath();ctx.ellipse(cloud.x,cloud.y,cloud.rx,cloud.ry,0,0,Math.PI*2);ctx.fill();
  }
  const sunGlow=ctx.createRadialGradient(155,170,4,155,170,190);
  sunGlow.addColorStop(0,'rgba(255,248,218,.95)');sunGlow.addColorStop(.14,'rgba(255,237,194,.55)');sunGlow.addColorStop(1,'rgba(255,230,190,0)');
  ctx.fillStyle=sunGlow;ctx.fillRect(0,0,380,360);
  texture=new THREE.CanvasTexture(canvas);texture.mapping=THREE.EquirectangularReflectionMapping;texture.encoding=THREE.sRGBEncoding;texture.needsUpdate=true;
  pmrem=new THREE.PMREMGenerator(targetRenderer);pmrem.compileEquirectangularShader();
  const environment=pmrem.fromEquirectangular(texture).texture;texture.dispose();pmrem.dispose();return environment;
 }catch(error){if(texture)texture.dispose();if(pmrem)pmrem.dispose();console.warn('Outdoor courtyard environment unavailable; using direct daylight only.',error);return null;}
}
function initLevel3Scene(){
 if(level3Renderer){level3Resize();return;}
 const canvas=$('level3SceneCanvas');
 level3Scene=new THREE.Scene();level3Scene.background=new THREE.Color(0xbcd8e2);level3Scene.fog=new THREE.Fog(0xc6d9d9,82,132);
 const skyCanvas=document.createElement('canvas');skyCanvas.width=8;skyCanvas.height=512;const skyCtx=skyCanvas.getContext('2d');
 const skyGradient=skyCtx.createLinearGradient(0,0,0,512);skyGradient.addColorStop(0,'#6f9fc5');skyGradient.addColorStop(.32,'#a9cce0');skyGradient.addColorStop(.66,'#dce5dc');skyGradient.addColorStop(.86,'#f4d9b2');skyGradient.addColorStop(1,'#f0d0a7');skyCtx.fillStyle=skyGradient;skyCtx.fillRect(0,0,8,512);
 const skyTexture=new THREE.CanvasTexture(skyCanvas);skyTexture.encoding=THREE.sRGBEncoding;
 const sky=new THREE.Mesh(new THREE.SphereGeometry(150,32,16),new THREE.MeshBasicMaterial({map:skyTexture,side:THREE.BackSide,depthWrite:false,fog:false}));sky.name='Procedural warm sky dome';level3Scene.add(sky);
 level3Camera=new THREE.PerspectiveCamera(45,1,.1,210);
 level3Renderer=new THREE.WebGLRenderer({canvas,antialias:true,alpha:false,powerPreference:'high-performance',preserveDrawingBuffer:true});
 level3Renderer.outputEncoding=THREE.sRGBEncoding;level3Renderer.toneMapping=THREE.ACESFilmicToneMapping;level3Renderer.toneMappingExposure=.84;
 level3Renderer.shadowMap.enabled=true;level3Renderer.shadowMap.type=THREE.PCFSoftShadowMap;level3Renderer.shadowMap.autoUpdate=true;
 const level3Environment=createLevel3DaylightEnvironment(level3Renderer);if(level3Environment)level3Scene.environment=level3Environment;
 // Clear-sky hemispheric illumination, warm directional sunlight and a cool skylight fill
 // keep shaded architecture readable without flattening the courtyard's depth.
 level3Scene.add(new THREE.HemisphereLight(0xeaf6ff,0x74604a,.96));
 const sun=new THREE.DirectionalLight(0xffe6c2,1.62);sun.position.set(-22,36,22);sun.castShadow=true;sun.shadow.mapSize.set(matchMedia('(pointer:coarse)').matches?2048:3072,matchMedia('(pointer:coarse)').matches?2048:3072);sun.shadow.camera.left=-29;sun.shadow.camera.right=29;sun.shadow.camera.top=32;sun.shadow.camera.bottom=-32;sun.shadow.camera.near=1;sun.shadow.camera.far=105;sun.shadow.bias=-.00012;sun.shadow.normalBias=.014;sun.shadow.radius=5;level3Scene.add(sun);
 const fill=new THREE.DirectionalLight(0xc7e5f6,.30);fill.position.set(20,17,-21);level3Scene.add(fill);
 const warmBounce=new THREE.DirectionalLight(0xffc98f,.16);warmBounce.position.set(3,8,27);level3Scene.add(warmBounce);
 const softTopFill=new THREE.DirectionalLight(0xffffff,.06);softTopFill.position.set(0,28,0);level3Scene.add(softTopFill);
 // Very restrained warm lantern bounce complements, rather than competes with, daylight.
 for(const [x,z] of [[-7,-1.1],[7,-1.1],[-13.1,-1.1],[13.1,-1.1]]){const lanternFill=new THREE.PointLight(0xffc77e,.10,9,2);lanternFill.position.set(x,2.8,z);level3Scene.add(lanternFill);}
 level3Yaw=.58;level3Pitch=.32;level3Distance=42;level3Target=new THREE.Vector3(0,3.1,0);
 level3BuildOriginalCourtyard();level3LoadOfferingModels();level3Resize();level3Renderer.shadowMap.needsUpdate=true;
 $('level3SceneStatus').textContent='Fixed camera · stylized offerings · three incense sticks · tactile stone, timber and glazed roof tiles';
 level3CaptureCover();
}
function enterLevel3(){
 if(currentLevel===2)leaveLevel2(true);else if(cameraRunning)stopCamera();
 currentLevel=3;document.body.classList.add('level3');
 window.startLevel3CenserSpriteLoop?.();
 $('levelSelectOverlay').classList.remove('show');$('levelSelectOverlay').setAttribute('aria-hidden','true');stopLevelGuideDuck();
 const overlay=$('level3SceneOverlay');overlay.classList.add('show','l3-environment-only');overlay.setAttribute('aria-hidden','false');
 if(level3CenserIntroDelayTimer){clearTimeout(level3CenserIntroDelayTimer);level3CenserIntroDelayTimer=0;}
 requestAnimationFrame(()=>{
  initLevel3Scene();level3Resize();level3ResetRitualProgress(false);level3CenserIntroPending=true;
  // Let visitors take in the complete imperial courtyard before the censer camera move begins.
  level3RequestRender();
  level3CenserIntroDelayTimer=window.setTimeout(()=>{
   level3CenserIntroDelayTimer=0;
   if(currentLevel!==3||!overlay.classList.contains('show')||!level3CenserIntroPending)return;
   level3RunFinalCenserShowcase();
  },1600);
 });
}
function leaveLevel3(){
 if(level3RitualCautionTimer)clearTimeout(level3RitualCautionTimer);
 level3RitualCautionTimer=0;level3RitualCautionActive=false;
 level3OfferingShotToken++;if(level3OfferingShotTimer){clearTimeout(level3OfferingShotTimer);level3OfferingShotTimer=0;}level3OfferingActionBusy=false;if(level3ShowcaseRAF){cancelAnimationFrame(level3ShowcaseRAF);level3ShowcaseRAF=0;}
 if(level3CenserIntroDelayTimer){clearTimeout(level3CenserIntroDelayTimer);level3CenserIntroDelayTimer=0;}
 level3CenserIntroPending=false;level3StepInputMode='mouse';level3InputChoicePending=false;level3ChoosingCamera=false;level3SyncInputModeUI();level3HideRitualDuckGuide();level3MoveCenserDuckCanvasTo('level3CenserGuideAvatar');
 $('level3SceneOverlay')?.classList.remove('censer-finale','l3-environment-only');
 level3StopMarkerCamera();level3RestoreFinalShowcaseFade();currentLevel=1;document.body.classList.remove('level3');level3FinalShowcaseAnimating=false;level3FinalShowcaseActive=false;
 if(level3CenserRoot)level3CenserRoot.rotation.y=level3CenserOriginalRotationY;
 if(level3CinematicDOF){level3CinematicDOF.dispose();level3CinematicDOF=null;}
 const overlay=$('level3SceneOverlay'),curtain=$('suisuiTransitionCurtain');if(curtain)curtain.classList.add('active');
 overlay.classList.remove('show');overlay.setAttribute('aria-hidden','true');if(level3RAF)cancelAnimationFrame(level3RAF);level3RAF=0;
 requestAnimationFrame(()=>showLevelSelectScreen());
}
/* Level 3 dialogue timing: keep each guide line visible long enough to read,
   and do not allow the matching action until that line has finished. */
let level3DuckSpeechUntil=0,level3DuckSpeechTimer=0,level3DuckSpeechActiveText='';
let level3DuckSpeechPendingText='',level3DuckSpeechNodStart=0;
let level3DuckSpeechWaiters=[],level3RitualAdvancePending=false,level3RitualAdvanceToken=0;

function level3DuckSpeechDuration(text){
 const words=String(text||'').trim().split(/\s+/).filter(Boolean).length;
 return Math.max(2000,Math.ceil(words*220));
}
function level3DuckSpeechCanAct(){
 return Date.now()>=level3DuckSpeechUntil&&!level3DuckSpeechPendingText;
}
function level3DuckSpeechUpdateControls(){
 const locked=!level3DuckSpeechCanAct()||!!level3RitualAdvancePending;
 const mouse=$('level3ChooseMouse'),camera=$('level3ChooseCamera');
 if(mouse)mouse.disabled=locked||!!level3ChoosingCamera;
 if(camera)camera.disabled=locked||!!level3ChoosingCamera;
 const change=$('level3ChangeModeBtn');
 if(change)change.disabled=locked||!!level3RitualAdvancePending||!!level3RitualBusy||!!level3OfferingActionBusy||!!level3ChoosingCamera;
 const clickHint=$('level3TargetClickHint');
 if(locked&&clickHint){clickHint.hidden=true;clickHint.setAttribute('aria-hidden','true');}
 else if(typeof level3PositionClickHint==='function'){level3PositionClickHint();}
}
function level3DuckSpeechResolveWaiters(){
 if(Date.now()<level3DuckSpeechUntil||level3DuckSpeechPendingText)return;
 const waiters=level3DuckSpeechWaiters.splice(0);
 waiters.forEach(resolve=>{try{resolve();}catch(_){}});
}
function level3ShowDuckSpeech(text,options={}){
 text=String(text||'').trim();
 if(!text)return;
 const node=$('level3DuckRitualText');
 if(!node)return;
 const force=!!options.force;
 if(text===level3DuckSpeechActiveText){
  if(node.textContent!==text)node.textContent=text;
  if(level3DuckSpeechPendingText===text)level3DuckSpeechPendingText='';
  level3DuckSpeechUpdateControls();
  return;
 }
 const now=Date.now();
 if(!force&&now<level3DuckSpeechUntil){
  level3DuckSpeechPendingText=text;
  level3DuckSpeechUpdateControls();
  return;
 }
 level3DuckSpeechPendingText='';
 if(level3DuckSpeechTimer){clearTimeout(level3DuckSpeechTimer);level3DuckSpeechTimer=0;}
 level3DuckSpeechActiveText=text;
 node.textContent=text;
 const duration=Math.max(2000,Number(options.duration)||level3DuckSpeechDuration(text));
 level3DuckSpeechUntil=now+duration;
 level3DuckSpeechNodStart=performance.now();
 level3DuckSpeechUpdateControls();
 level3DuckSpeechTimer=setTimeout(()=>{
  level3DuckSpeechTimer=0;
  if(level3DuckSpeechPendingText&&level3DuckSpeechPendingText!==level3DuckSpeechActiveText){
   const next=level3DuckSpeechPendingText;
   level3DuckSpeechPendingText='';
   level3ShowDuckSpeech(next,{force:true});
   return;
  }
  level3DuckSpeechPendingText='';
  level3DuckSpeechUntil=0;
  level3DuckSpeechUpdateControls();
  level3DuckSpeechResolveWaiters();
 },duration);
}
function level3DuckSpeechWait(){
 return new Promise(resolve=>{
  if(level3DuckSpeechCanAct()){resolve();return;}
  level3DuckSpeechWaiters.push(resolve);
 });
}
function level3ResetDuckSpeech(){
 if(level3DuckSpeechTimer){clearTimeout(level3DuckSpeechTimer);level3DuckSpeechTimer=0;}
 level3DuckSpeechUntil=0;
 level3DuckSpeechActiveText='';
 level3DuckSpeechPendingText='';
 level3DuckSpeechNodStart=0;
 const waiters=level3DuckSpeechWaiters.splice(0);
 waiters.forEach(resolve=>{try{resolve();}catch(_){}});
 level3DuckSpeechUpdateControls();
}
window.level3ShowDuckSpeech=level3ShowDuckSpeech;
window.level3DuckSpeechDuration=level3DuckSpeechDuration;
window.level3DuckSpeechCanAct=level3DuckSpeechCanAct;
window.level3DuckSpeechWait=level3DuckSpeechWait;
window.level3ResetDuckSpeech=level3ResetDuckSpeech;
window.level3IsOfferingActionBusy=()=>!!level3OfferingActionBusy;

/* All Level 3 input paths respect the same speech lock. */
const level3OriginalCanUseInput=level3CanUseInput;
level3CanUseInput=function(source){
 return !level3RitualAdvancePending&&level3DuckSpeechCanAct()&&level3OriginalCanUseInput.call(this,source);
};
const level3OriginalIsClickStageReady=level3IsClickStageReady;
level3IsClickStageReady=function(){
 // Keep the CLICK label visible while Suisui Duck is speaking.
 // Actual activation is still blocked by level3CanUseInput / level3RunPrimaryAction
 // until the current line has finished.
 return !level3RitualAdvancePending&&level3OriginalIsClickStageReady.call(this);
};
const level3OriginalChooseStepInput=level3ChooseStepInput;
level3ChooseStepInput=async function(mode){
 if(level3RitualAdvancePending||!level3DuckSpeechCanAct())return;
 return level3OriginalChooseStepInput.apply(this,arguments);
};
const level3OriginalReopenInputChoice=level3ReopenInputChoice;
level3ReopenInputChoice=function(){
 if(level3RitualAdvancePending||!level3DuckSpeechCanAct())return;
 return level3OriginalReopenInputChoice.apply(this,arguments);
};
const level3OriginalRunPrimaryAction=level3RunPrimaryAction;
level3RunPrimaryAction=function(){
 if(level3RitualAdvancePending||!level3DuckSpeechCanAct())return;
 return level3OriginalRunPrimaryAction.apply(this,arguments);
};
const level3OriginalSyncInputModeUI=level3SyncInputModeUI;
level3SyncInputModeUI=function(){
 level3OriginalSyncInputModeUI.apply(this,arguments);
 level3DuckSpeechUpdateControls();
};
const level3OriginalResetRitualProgress=level3ResetRitualProgress;
level3ResetRitualProgress=function(){
 level3RitualAdvancePending=false;
 level3RitualAdvanceToken++;
 level3ResetDuckSpeech();
 window.level3DuckSpriteClearFeedback?.();
 return level3OriginalResetRitualProgress.apply(this,arguments);
};
const level3OriginalHideRitualDuckGuide=level3HideRitualDuckGuide;
level3HideRitualDuckGuide=function(){
 level3OriginalHideRitualDuckGuide.apply(this,arguments);
 level3ResetDuckSpeech();
};

function level3GetDuckStepSpeech(index,mode=level3StepInputMode,choicePending=level3InputChoicePending,caution=level3RitualCautionActive){
 const placed=key=>!!level3RitualItems[key]?.userData?.l3Placed;
 const wineCount=['cup1','cup2','cup3'].filter(placed).length;
 if(caution&&index===0)
  return 'Royal ceremonies in ancient China followed very strict rules. Be careful! Stay close to my guidance and follow each step in order so we do not make a mistake.';
 if(choicePending)
  return index===1
   ?'Choose how to play Steps 2–5: Mouse or Camera Recognition. You can change modes here later.'
   :`Step ${index+1}: Choose Mouse or Camera Recognition to continue the current offering without restarting it.`;
 switch(index){
  case 0:
   return "Welcome to the royal altar! Let's help the emperor enter along the central path. Click the glowing emperor to begin, and I'll guide you from here.";
  case 1:
   if(placed('incense'))return "The incense is now burning in the bronze censer. Let's continue with the jade and silk offerings.";
   return mode==='marker'
    ?'Camera mode is ready. Scan ID3 to place the incense in the central censer.'
    :'Let’s welcome the spirits. Click the glowing incense to place it in the censer.';
  case 2:
   if(placed('silk'))return 'Excellent! The jade and silk have both been presented.';
   if(placed('jade'))return mode==='marker'
    ?"Lovely, the jade is on the altar! Now show ID4 again for the silk, after moving the marker completely out of view."
    :'Lovely, the jade is on the altar! Now click the glowing silk to offer it.';
   return mode==='marker'
    ?'Scan ID4 for the jade. Remove the marker from view, then scan ID4 again for the silk.'
    :'Offer the jade first, then the silk. Click each glowing gift in turn.';
  case 3:
   if(placed('grain'))return 'Excellent! The meat and grain are now on the altar.';
   if(placed('meat'))return mode==='marker'
    ?'Show ID5 again to present the grain, after removing the marker.'
    :'The meat is ready. Now click the glowing grain.';
   return mode==='marker'
    ?'Scan ID5 once for meat. Move it out of the camera, then scan ID5 again for grain.'
    :'Click the glowing meat first, then the grain, to place both offerings.';
  case 4:
   if(wineCount>=3)return 'All three wine offerings have been made. Well done!';
   if(wineCount===2)return mode==='marker'
    ?'Remove ID6 and scan it again for the last cup.'
    :"We're almost finished with the wine! Just one more cup. Click the glowing third cup.";
   if(wineCount===1)return mode==='marker'
    ?'Remove ID6 from view, then scan it again for the second cup.'
    :'That was a beautiful first wine offering! Now click the glowing second cup.';
   return mode==='marker'
    ?'Scan ID6 for the first wine cup. Remove it and rescan for each remaining cup.'
    :'Click the glowing first wine cup, then the second and third in order.';
  case 5:
   return 'Great work! The four offering steps are complete. Mouse control is back. Click the glowing emperor to begin the bowing.';
  case 6:
   return "The prayer has been read. Now let's send the spirits off with care. Click the glowing prayer scroll to burn the prepared prayer paper in the ritual brazier.";
  case 7:
   return "You did wonderfully! Let's clear the altar respectfully and guide the emperor back along the path. Click the glowing emperor to complete the ceremony.";
  default:return '';
 }
}
function level3DuckSuccessSpeech(key,step,mode){
 return level3GetDuckStepSpeech(step,mode,false,false);
}
/* v44: merge the ritual-step guide into Suisui Duck's introduction and consolidate actions under the camera module. */
(function installLevel3DuckGuideLayout(){
 const overlay=$('level3SceneOverlay');
 const hud=$('level3RitualHUD');
 const guideCard=hud&&hud.querySelector('.l3GuideCard');
 const toolsCard=hud&&hud.querySelector('.l3ToolsCard');
 const duckGuide=$('level3DuckRitualGuide');
 const bubble=duckGuide&&duckGuide.querySelector('.l3DuckRitualBubble');
 if(!overlay||!hud||!guideCard||!toolsCard||!duckGuide||!bubble)return;

 // Put step number and progress directly into the duck's introduction panel.
 const kicker=$('level3DuckRitualKicker');
 const stepPill=$('level3StepPill');
 const progressTrack=guideCard.querySelector('.l3ProgressTrack');
 const stepRail=$('level3EightSteps');
 const actionIntro=$('level3ActionIntro');
 const stepMeta=document.createElement('div');
 stepMeta.className='l3DuckStepMeta';
 if(stepPill)stepMeta.appendChild(stepPill);
 if(progressTrack)stepMeta.appendChild(progressTrack);
 if(kicker&&kicker.parentNode===bubble)kicker.insertAdjacentElement('afterend',stepMeta);
 else bubble.insertBefore(stepMeta,bubble.firstChild);
 if(stepRail){
  stepRail.classList.add('l3DuckStepRail');
  const title=$('level3DuckRitualTitle');
  if(title)title.insertAdjacentElement('afterend',stepRail);
  else bubble.appendChild(stepRail);
 }
 if(actionIntro){
  actionIntro.classList.add('l3DuckStepActionIntro');
  const rail=stepRail||$('level3DuckRitualText');
  if(rail)rail.insertAdjacentElement('afterend',actionIntro);
  else bubble.appendChild(actionIntro);
 }

 // Third-level step controls are no longer in MARKER SCAN.
 // The existing action nodes stay inside the hidden guide card only for legacy JS references;
 // all progression happens by clicking the highlighted 3D model or scanning a marker.

 // The old standalone RITUAL GUIDE card is no longer part of the interface.
 guideCard.classList.add('l3GuideCard-replaced');
 hud.classList.add('l3Hud-camera-only');
 duckGuide.classList.add('l3PersistentStepGuide');

 function syncDuckStepIntroduction(){
  const index=Math.max(0,Math.min(7,level3RitualStep||0));
  const step=LEVEL3_RITUAL_STEPS[index];
  if(!step)return;
  const duckKicker=$('level3DuckRitualKicker');
  const duckTitle=$('level3DuckRitualTitle');
  if(duckKicker)duckKicker.innerHTML='SUISUI DUCK <span>YOUR GUIDE</span>';
  if(duckTitle)duckTitle.textContent='';
  const feedbackRestored=window.level3DuckSpriteRestoreSpeech?.(index)||false;
  if(!feedbackRestored){
   const desired=level3GetDuckStepSpeech(index,level3StepInputMode,level3InputChoicePending,level3RitualCautionActive);
   if(window.level3ShowDuckSpeech)window.level3ShowDuckSpeech(desired);
   else{
    const duckText=$('level3DuckRitualText');
    if(duckText)duckText.textContent=desired;
   }
  }
  level3SyncInputModeUI();
  // No step-action buttons: the next object is highlighted directly inside the 3D scene.
 }

 // Keep the guide introduction synchronized whenever the ritual advances or an item is placed.
 const originalUpdateRitualUI=level3UpdateRitualUI;
 level3UpdateRitualUI=function(){
  originalUpdateRitualUI.apply(this,arguments);
  syncDuckStepIntroduction();
 };

 // Marker feedback is shown as a small status notice; it no longer replaces or dismisses the step guide.
 const originalShowRitualDuckGuide=level3ShowRitualDuckGuide;
 level3ShowRitualDuckGuide=function(kind,markerId){
  originalShowRitualDuckGuide.apply(this,arguments);
  if(kind==='wrong')level3SetNotice('Let’s follow the offerings in order. I’ll show you what comes next.');
  else if(kind==='accepted')level3SetNotice('That marker worked! Let’s carry on together.');
  if(level3DuckGuideTimer){clearTimeout(level3DuckGuideTimer);level3DuckGuideTimer=0;}
  const guide=$('level3DuckRitualGuide');
  if(guide){guide.classList.add('show');guide.setAttribute('aria-hidden','false');}
  if(overlay)overlay.classList.add('duck-guide-active');
  if(kind==='accepted'){
   // Scanning starts the matching placement action; keep the current instruction
   // visible without restarting its reading timer or flashing an unrelated line.
   const kicker=$('level3DuckRitualKicker'),title=$('level3DuckRitualTitle'),copy=$('level3DuckRitualText');
   if(kicker)kicker.innerHTML='SUISUI DUCK <span>YOUR GUIDE</span>';
   if(title)title.textContent='';
   if(copy&&level3DuckSpeechActiveText)copy.textContent=level3DuckSpeechActiveText;
   return;
  }
  if(kind==='wrong'){
   // The red-cross feedback immediately replaces this warning with the precise
   // marker correction, so do not briefly restore the normal step instruction.
   return;
  }
  syncDuckStepIntroduction();
 };

 window.level3RefreshDuckGuideSpeech=syncDuckStepIntroduction;
 syncDuckStepIntroduction();
})();

$('level1BackToLevels').addEventListener('click',()=>{
 if(cameraRunning)stopCamera();
 closeDuckViewer();
 $('discoveryModal')?.classList.remove('show');
 $('level1BriefingOverlay')?.classList.remove('show');
 showLevelSelectScreen();
});
$('level2BackToLevels').addEventListener('click',()=>{
 leaveLevel2(true);
 showLevelSelectScreen();
});
$('level3BackToLevels').addEventListener('click',leaveLevel3);
$('level3ResetView')?.addEventListener('click',()=>level3SetCamera());
const level3Canvas=$('level3SceneCanvas');
// The ritual camera remains fixed; the finale is an automatic presentation only.
// No pointer-drag handler is installed on the censer, so its model cannot be rotated by hand.
level3Canvas.style.cursor='crosshair';
level3Canvas.addEventListener('contextmenu',e=>e.preventDefault());
level3Canvas.addEventListener('pointerup',e=>{if(e.isPrimary!==false&&(e.button===0||e.pointerType==='touch'))level3HandleScenePointer(e);});
const level3TargetClickLabel=$('level3TargetClickHint');
if(level3TargetClickLabel){
 level3TargetClickLabel.style.pointerEvents='auto';
 level3TargetClickLabel.style.cursor='pointer';
 level3TargetClickLabel.setAttribute('role','button');
 level3TargetClickLabel.setAttribute('tabindex','0');
 const activateTarget=()=>{
  if(!level3IsClickStageReady()||level3RitualBusy||level3OfferingActionBusy||!level3CanUseInput('mouse'))return;
  const key=level3CurrentClickTargetKey();
  const target=level3CurrentClickObject(key);
  if(!key||!target||!target.visible||level3ClickHintDismissedToken===level3RitualStep+':'+key)return;
  if(key==='emperor'||key==='prayer'){
   level3DismissClickHint(key);level3RunPrimaryAction();
  }else if(level3SelectRitualItem(key,'mouse')){
   level3DismissClickHint(key);
  }
 };
 level3TargetClickLabel.addEventListener('pointerup',e=>{if(e.button===0){e.stopPropagation();activateTarget();}});
 level3TargetClickLabel.addEventListener('keydown',e=>{if(e.key==='Enter'||e.key===' '){e.preventDefault();activateTarget();}});
}
window.addEventListener('resize',level3Resize);
// Level 1 reset and mirror buttons were removed; existing camera mirroring remains enabled.

boot();
})();
