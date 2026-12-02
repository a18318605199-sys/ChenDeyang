
(function(){
 'use strict';
 // Embedded user's original artifact GLB; no separate model file needed alongside the HTML.
 const ARTIFACT_GLB_BASE64='assets/models/artifact-glb-base64.glb';
 const layer=document.getElementById('artifactStoryOverlay');
 const openButton=document.getElementById('artifactStoryOpen');
 const mount=document.getElementById('artifactStoryModelMount');
 const canvas=document.getElementById('artifactStoryArtifactCanvas');
 const loading=document.getElementById('artifactStoryModelLoading');
 const reset=document.getElementById('artifactStoryResetView');
 const previous=document.getElementById('artifactStoryPrevious');
 const next=document.getElementById('artifactStoryNext');
 const counter=document.getElementById('artifactStoryPageCounter');
 const pageName=document.getElementById('artifactStoryPageName');
 const hint=document.getElementById('artifactStoryUnlockHint');
 const copyDuck=document.getElementById('artifactStoryCopyDuck');
 const copyCenser=document.getElementById('artifactStoryCopyCenser');
 const copySide=document.getElementById('artifactStoryCopySide');
 const caption=document.getElementById('artifactStoryModelCaption');
 const museumSideObjects={
  "chenghuaTripod": {title:"Ming Yongle Blue-and-White Two-Handled Tripod Censer with Sea-and-Cliff Motif",name:"Ming Yongle Blue-and-White Two-Handled Tripod Censer with Sea-and-Cliff Motif",html:"<div class=\"artifactStoryEra\">MING DYNASTY · YONGLE · 1403–1424</div>\n<h3>Ming Yongle Blue-and-White Two-Handled Tripod Censer with Sea-and-Cliff Motif</h3>\n<p class=\"artifactStoryLead\">This porcelain censer combines a three-legged, two-handled ding-inspired shape with cobalt-blue waves and stylized cliffs.</p>\n<div class=\"artifactStoryFacts\"><span>JINGDEZHEN IMPERIAL KILNS</span><span>UNDERGLAZE COBALT BLUE</span></div>\n<div class=\"artifactStorySections\"><div class=\"artifactStorySection\"><span class=\"artifactStorySectionNo\">01</span><div><h4>Sea and cliff design</h4><p>Rolling waves and cliffs invoke enduring stability and peace, a familiar symbolic language on early Ming court porcelain.</p></div></div><div class=\"artifactStorySection\"><span class=\"artifactStorySectionNo\">02</span><div><h4>Ritual form</h4><p>Two handles and three feet echo the form of ancient bronze ritual vessels. This two-handled, tripod form recalls ancient bronze ritual vessels.</p></div></div></div>\n<div class=\"artifactStorySources\"><span>SOURCES</span><a href=\"https://www.dpm.org.cn/\" target=\"_blank\" rel=\"noopener noreferrer\">Palace Museum · Ming blue-and-white porcelain</a></div>"},
    "zhengdeBowl": {title:"Ming Zhengde Blue-and-White Scrolling Bao-Xiang Flower Wide-Mouthed Bowl",name:"Ming Zhengde Blue-and-White Scrolling Bao-Xiang Flower Wide-Mouthed Bowl",html:"<div class=\"artifactStoryEra\">MING DYNASTY · ZHENGDE REIGN · 1506–1521</div>\n<h3>Ming Zhengde Blue-and-White Scrolling Bao-Xiang Flower Wide-Mouthed Bowl</h3>\n<p class=\"artifactStoryLead\">The flaring rim and cobalt-blue scrolling floral design are typical features of Ming blue-and-white porcelain. The exact inventory entry for this named bowl has not yet been independently matched to a published Jingdezhen museum catalogue.</p>\n<div class=\"artifactStoryFacts\"><span>JINGDEZHEN IMPERIAL KILN TRADITION</span><span>UNDERGLAZE BLUE</span></div>\n<div class=\"artifactStorySections\">\n<div class=\"artifactStorySection\"><span class=\"artifactStorySectionNo\">01</span><div><h4>Underglaze blue</h4><p>Blue-and-white patterns were painted in cobalt pigment, covered with transparent glaze and fired at high temperature.</p></div></div>\n<div class=\"artifactStorySection\"><span class=\"artifactStorySectionNo\">02</span><div><h4>Floral decoration</h4><p>Interlacing floral stems were popular on Zhengde-period bowls. Baoxiang is a stylized ornamental flower motif; the identification of the flowers on an individual vessel should follow its museum label.</p></div></div>\n</div>\n<div class=\"artifactStorySources\"><span>SOURCES</span><a href=\"https://jdz.gov.cn/zwzx/jrcd/t1076204.shtml\" target=\"_blank\" rel=\"noopener noreferrer\">Jingdezhen City Government · Blue-and-White Technique</a> <span aria-hidden=\"true\">·</span> <a href=\"https://art.people.com.cn/n1/2017/1215/c226026-29710251.html\" target=\"_blank\" rel=\"noopener noreferrer\">People’s Daily · Zhengde Museum Comparisons</a></div>"},
  "xuandePeacockCup": {title:"Ming Xuande Peacock-Green-Glazed Target Cup",name:"Ming Xuande Peacock-Green-Glazed Target Cup",html:"<div class=\"artifactStoryEra\">MING DYNASTY · XUANDE REIGN · 1426–1435</div>\n<h3>Ming Xuande Peacock-Green-Glazed Target Cup</h3>\n<p class=\"artifactStoryLead\">A peacock-green-glazed stem cup from the Xuande period, identified in reporting on the Jingdezhen Imperial Kiln Museum collection. Its broad bowl sits atop a slender raised foot.</p>\n<div class=\"artifactStoryFacts\"><span>JINGDEZHEN IMPERIAL KILN MUSEUM</span><span>PEACOCK-GREEN GLAZE</span></div>\n<div class=\"artifactStorySections\">\n<div class=\"artifactStorySection\"><span class=\"artifactStorySectionNo\">01</span><div><h4>Peacock-green glaze</h4><p>Peacock-green is a copper-coloured blue-green glaze produced by controlled firing. Jingdezhen made this glaze during multiple Ming reigns.</p></div></div>\n<div class=\"artifactStorySection\"><span class=\"artifactStorySectionNo\">02</span><div><h4>Distinctive shape</h4><p>The raised foot gives the vessel its recognisable silhouette. Such stem-cup forms appear among Ming court ceramic wares; the precise use of this individual piece is not established by the cited record.</p></div></div>\n</div>\n<div class=\"artifactStorySources\"><span>SOURCES</span><a href=\"https://m.thepaper.cn/newsDetail_forward_33618820\" target=\"_blank\" rel=\"noopener noreferrer\">The Paper · Xuande Cup at Jingdezhen Museum</a> <span aria-hidden=\"true\">·</span> <a href=\"https://ggzl.dpm.org.cn/app/api/app/exhibitionListPc/151\" target=\"_blank\" rel=\"noopener noreferrer\">Palace Museum · Ming Peacock-Green Glaze</a></div>"},
  "chenghuaGreenBox": {title:"Ming Chenghua White-Glazed Green-Painted Scroll-and-Lingzhi Covered Box",name:"Ming Chenghua White-Glazed Green-Painted Scroll-and-Lingzhi Covered Box",html:"<div class=\"artifactStoryEra\">MING DYNASTY · CHENGHUA REIGN · 1465–1487</div>\n<h3>Ming Chenghua White-Glazed Green-Painted Scroll-and-Lingzhi Covered Box</h3>\n<p class=\"artifactStoryLead\">This small covered box has a white-glazed ground with green scroll and lingzhi decoration. The description follows the Palace Museum exhibition catalogue of Jingdezhen imperial-kiln finds; the game model is a stylized interpretation.</p>\n<div class=\"artifactStoryFacts\"><span>CHENGHUA IMPERIAL KILN CERAMICS</span><span>WHITE GLAZE · GREEN DECORATION</span></div>\n<div class=\"artifactStorySections\">\n<div class=\"artifactStorySection\"><span class=\"artifactStorySectionNo\">01</span><div><h4>A scroll of lingzhi</h4><p>Lingzhi fungus motifs were associated with wishes for longevity. The green leaves and curling scrolls create an ornamental band around the lid and body.</p></div></div>\n<div class=\"artifactStorySection\"><span class=\"artifactStorySectionNo\">02</span><div><h4>White glaze and green painting</h4><p>The catalogue identifies this type as a white-glazed box with green-painted scrolling lingzhi ornament. It should not be confused with the different vermilion-red-ground green-painted box also documented from the Chenghua imperial kiln.</p></div></div>\n</div>\n<div class=\"artifactStorySources\"><span>SOURCES</span><a href=\"https://ggzl.dpm.org.cn/app/api/app/exhibitionListPc/21\" target=\"_blank\" rel=\"noopener noreferrer\">Palace Museum · Imperial Kiln Exhibition Catalogue</a> <span aria-hidden=\"true\">·</span> <a href=\"https://ggzl.dpm.org.cn/app/api/app/exhibitionListPc/151\" target=\"_blank\" rel=\"noopener noreferrer\">Palace Museum · Chenghua Glazed Ceramics</a></div>"},
  "yongleWaterdrop": {title:"Ming Yongle White-Glazed Water Dropper",name:"Ming Yongle White-Glazed Water Dropper",html:"<div class=\"artifactStoryEra\">MING DYNASTY · YONGLE REIGN · 1403–1424</div>\n<h3>Ming Yongle White-Glazed Water Dropper</h3>\n<p class=\"artifactStoryLead\">A small white-glazed vessel identified among the Jingdezhen Imperial Kiln Museum exhibits. Water droppers were traditionally used to add controlled amounts of water when preparing ink.</p>\n<div class=\"artifactStoryFacts\"><span>JINGDEZHEN IMPERIAL KILN MUSEUM</span><span>WHITE-GLAZED PORCELAIN</span></div>\n<div class=\"artifactStorySections\">\n<div class=\"artifactStorySection\"><span class=\"artifactStorySectionNo\">01</span><div><h4>A useful writing implement</h4><p>Water droppers belong to the equipment of a scholar’s writing desk. A narrow opening or pouring lip helps release water in small amounts.</p></div></div>\n<div class=\"artifactStorySection\"><span class=\"artifactStorySectionNo\">02</span><div><h4>Yongle white porcelain</h4><p>Jingdezhen was celebrated for its soft white glazes during the Yongle reign. “Sweet-white” describes a renowned Yongle glaze tradition, but this particular exhibit should be called white-glazed unless its catalogue specifies otherwise.</p></div></div>\n</div>\n<div class=\"artifactStorySources\"><span>SOURCES</span><a href=\"https://www.sohu.com/a/816612738_121106994\" target=\"_blank\" rel=\"noopener noreferrer\">Jingdezhen Museum Exhibits · Illustrated Report</a> <span aria-hidden=\"true\">·</span> <a href=\"https://paper.people.com.cn/rmrbhwb/html/2023-07/18/content_26006253.htm\" target=\"_blank\" rel=\"noopener noreferrer\">People’s Daily · Yongle White Porcelain</a></div>"}
 };
 if(!layer||!openButton||!mount||!canvas||!loading||!reset||!previous||!next||!copyDuck||!copyCenser)return;
 let renderer=null,scene=null,cam=null,pivot=null,T=null,initialized=false,renderFrame=0;
 const cached={duck:null,censer:null},pending={duck:null,censer:null};
 let active='duck',targetZoom=5.45,viewWidth=0,viewHeight=0;
 const pointers=new Map();let priorPinchDistance=0;
 const unlocked=()=>true;
 const isVisible=()=>!layer.hidden&&layer.classList.contains('is-open');
 const showMessage=(message)=>{loading.classList.remove('is-hidden');loading.textContent=message;};
 const hideMessage=()=>{loading.classList.add('is-hidden');};
 function updateUnlockUI(){
  if(hint)hint.hidden=true;
  if(active==='censer'&&!unlocked())active='duck';
  syncContent();
 }
 function syncContent(){
  const isDuck=active==='duck',isCenser=active==='censer',side=museumSideObjects[active];
  copyDuck.hidden=!isDuck;copyCenser.hidden=!isCenser;copySide.hidden=!side;
  copyDuck.setAttribute('aria-hidden',String(!isDuck));copyCenser.setAttribute('aria-hidden',String(!isCenser));
  copySide.setAttribute('aria-hidden',String(!side));
  if(side)copySide.innerHTML=side.html;
  if(hint)hint.hidden=true;
  if(counter)counter.textContent='';
  if(pageName)pageName.textContent=side?.title||(isDuck?'Suisui Duck':'Yongle Censer');
  caption.textContent=side?side.title.toUpperCase():isDuck?'SUISUI DUCK · CHENGHUA':'YONGLE CENSER';
  canvas.setAttribute('aria-label',(side?.name|| (isDuck?'Suisui Duck incense burner':'Yongle blue-and-white censer'))+'. Drag to rotate; scroll to zoom.');
 }
 function fitCanvas(){
  if(!renderer||!cam||!isVisible())return;
  const w=Math.max(2,Math.round(mount.clientWidth)),h=Math.max(2,Math.round(mount.clientHeight));
  if(w===viewWidth&&h===viewHeight)return;
  viewWidth=w;viewHeight=h;
  renderer.setSize(w,h,false);cam.aspect=w/h;cam.updateProjectionMatrix();
 }
 function resetView(){
  targetZoom=active==='censer'?5.6:5.45;
  if(pivot)pivot.rotation.set(0,active==='duck'?Math.PI/4:Math.PI/5,0);
  if(cam){cam.position.set(0,.15,targetZoom);cam.lookAt(0,0,0);}
 }
 function renderLoop(){
  renderFrame=0;
  if(!isVisible()||!renderer||!cam||!scene)return;
  fitCanvas();
  if(cached[active])renderer.render(scene,cam);
  renderFrame=requestAnimationFrame(renderLoop);
 }
 function startLoop(){if(!renderFrame&&renderer&&isVisible())renderFrame=requestAnimationFrame(renderLoop);}
 function buildViewer(){
  T=window.THREE;
  if(!T||!T.WebGLRenderer||!T.GLTFLoader)throw new Error('3D engine is not ready. Refresh the page and try again.');
  scene=new T.Scene();cam=new T.PerspectiveCamera(38,1,.1,100);
  cam.position.set(0,.15,targetZoom);cam.lookAt(0,0,0);
  renderer=new T.WebGLRenderer({canvas,antialias:true,alpha:true,powerPreference:'low-power'});
  renderer.setPixelRatio(Math.min(window.devicePixelRatio||1,window.suisuiMobile?1:1.6));
  renderer.setClearColor(0xffffff,0);
  renderer.outputEncoding=T.sRGBEncoding;
  renderer.toneMapping=T.ACESFilmicToneMapping;renderer.toneMappingExposure=.94;
  scene.add(new T.HemisphereLight(0xffffff,0xd9c4a0,1.13));
  const key=new T.DirectionalLight(0xfff4df,1.38);key.position.set(-3,5,6);scene.add(key);
  const fill=new T.DirectionalLight(0xc8dcea,.56);fill.position.set(4,2.5,2.5);scene.add(fill);
  const rim=new T.DirectionalLight(0xffdfb3,.49);rim.position.set(0,4,-5);scene.add(rim);
  pivot=new T.Group();scene.add(pivot);initialized=true;fitCanvas();
 }
 function getLoader(){
  if(typeof loader!=='undefined'&&loader&&typeof loader.parse==='function')return loader;
  if(!T.GLTFLoader||!T.DRACOLoader)throw new Error('Compressed models need the Draco decoder; reload the page.');
  const gl=new T.GLTFLoader(),draco=new T.DRACOLoader();
  draco.setDecoderPath(window.suisuiDracoDecoderPath||'https://cdn.jsdelivr.net/npm/three@0.147.0/examples/js/libs/draco/gltf/');
  gl.setDRACOLoader(draco);return gl;
 }
 const parseBuffer=(buffer)=>new Promise((resolve,reject)=>{
  try{getLoader().parse(buffer,'',gltf=>gltf?.scene?resolve(gltf.scene):reject(new Error('GLB has no scene.')),reject);}
  catch(error){reject(error);}
 });
 function prepareArtifact(root,kind){
  // Level 03's 3D model uses a deliberately softened, cartoon-like material treatment.
  if(kind==='censer'&&typeof level3PrepareImportedCenserModel==='function'){
   root=level3PrepareImportedCenserModel(root,1.2,'Yongle censer story');
  }
  root.updateMatrixWorld(true);
  const bounds=new T.Box3().setFromObject(root),dim=bounds.getSize(new T.Vector3()),center=bounds.getCenter(new T.Vector3());
  const largest=Math.max(dim.x,dim.y,dim.z);
  if(!Number.isFinite(largest)||largest<1e-6)throw new Error('Invalid model dimensions.');
  const holder=new T.Group();root.position.sub(center);holder.add(root);
  holder.scale.setScalar((kind==='duck'?2.86:kind==='censer'?2.96:2.68)/largest);
  root.traverse(obj=>{
   if(!obj.isMesh)return;
   obj.castShadow=false;obj.receiveShadow=false;
   (Array.isArray(obj.material)?obj.material:[obj.material]).forEach(mat=>{
    if(mat){mat.side=T.DoubleSide;mat.needsUpdate=true;}
   });
  });
  return holder;
 }
 async function loadArtifact(kind){
  if(cached[kind])return cached[kind];
  if(pending[kind])return pending[kind];
  pending[kind]=(async()=>{
   let buffer;
   if(kind==='duck'){
    const response=await fetch(ARTIFACT_GLB_BASE64);if(!response.ok)throw new Error('Artifact model download failed');buffer=await response.arrayBuffer();
   }else if(kind==='censer'||museumSideObjects[kind]){
    // GLB collections are private to the game's main closure. Use its exported
    // bridge so gallery details and excavation always display the SAME model.
    if(typeof window.__suisuiMuseumGetLevelModel!=='function')
      throw new Error('Level 01 model bridge unavailable.');
    const original=await window.__suisuiMuseumGetLevelModel(kind);
    const model=prepareArtifact(original,kind);
    cached[kind]=model;
    if(active===kind&&pivot){pivot.clear();pivot.add(model);hideMessage();resetView();}
    return model;
   }else throw new Error('Unknown museum artifact: '+kind);
   const gltfRoot=await parseBuffer(buffer);
   if(museumSideObjects[kind]){
     // Match Level 01's glazed ceramic material treatment when using the bundled GLB fallback.
     gltfRoot.traverse(node=>{
       if(!node.isMesh||!node.material)return;
       for(const mat of (Array.isArray(node.material)?node.material:[node.material])){
         if(!mat)continue;
         mat.roughness=.19;mat.metalness=0;mat.bumpMap=null;mat.bumpScale=0;mat.normalMap=null;
         if('clearcoat' in mat){mat.clearcoat=.42;mat.clearcoatRoughness=.12;}
         if('envMapIntensity' in mat)mat.envMapIntensity=1.15;
         mat.needsUpdate=true;
       }
     });
   }
   const model=prepareArtifact(gltfRoot,kind);
   cached[kind]=model;
   if(active===kind&&pivot){pivot.clear();pivot.add(model);hideMessage();resetView();}
   return model;
  })().catch(error=>{
    console.error('Artifact Story model could not be loaded:',error);
    if(active===kind)showMessage('3D model unavailable. Check your connection and try again.');
    throw error;
  }).finally(()=>{pending[kind]=null;});
  return pending[kind];
 }
 function displayArtifact(kind){
  if(kind==='censer'&&!unlocked())return;
  active=kind;pointers.clear();priorPinchDistance=0;
  syncContent();
  if(!initialized)return;
  pivot.clear();resetView();
  if(cached[kind]){pivot.add(cached[kind]);hideMessage();}
  else{showMessage('Loading 3D artifact…');loadArtifact(kind).catch(()=>{});}
  startLoop();
 }
 function openViewer(){
  if(!isVisible())return;
  try{
   const requested=window.__suisuiMuseumRequestedExhibit||'duck';
   active=requested;updateUnlockUI();if(!initialized)buildViewer();
   displayArtifact(active);fitCanvas();startLoop();
  }catch(error){console.error(error);showMessage('3D preview unavailable. Refresh the page to retry.');}
 }
 // Refresh the reader when a museum item is awarded, including while it is open.
 window.addEventListener('suisui-museum-collection-changed',()=>{
  updateUnlockUI();
 });
 // Read persisted museum awards every time the story is opened.
 window.addEventListener('suisui-artifact-detail-open',()=>requestAnimationFrame(openViewer));
 // Gallery thumbnails only need the parser and object graph, not the hidden detail viewer's
 // WebGL context. Initializing that hidden renderer used to make all previews depend
 // on a zero-sized, invisible canvas and could exhaust the browser's WebGL contexts.
 window.__suisuiGalleryThumbnailModel=async kind=>{
  T=window.THREE;
  if(!T?.WebGLRenderer||!T?.GLTFLoader)throw new Error('The 3D loader is not ready.');
  if(kind!=='duck'){
   if(typeof window.__suisuiMuseumGetLevelModel!=='function')
    throw new Error('Level 01 model bridge not ready.');
   const original=await window.__suisuiMuseumGetLevelModel(kind);
   return prepareArtifact(original,kind);
  }
  // The historical duck incense burner is a different, original museum GLB.
  const original=await loadArtifact('duck');
  return original.clone(true);
 };
 previous.addEventListener('click',()=>displayArtifact('duck'));
 next.addEventListener('click',()=>displayArtifact('censer'));
 // Keyboard navigation for the sequential story reader.
 [previous,next].forEach(button=>button.addEventListener('keydown',e=>{
  if(e.key==='ArrowLeft'&&!previous.disabled){e.preventDefault();displayArtifact('duck');previous.focus();}
  if(e.key==='ArrowRight'&&!next.disabled){e.preventDefault();displayArtifact('censer');next.focus();}
 }));
 const closeButton=document.getElementById('artifactStoryClose');
 if(closeButton)closeButton.addEventListener('click',()=>{pointers.clear();priorPinchDistance=0;if(renderFrame){cancelAnimationFrame(renderFrame);renderFrame=0;}});
 reset.addEventListener('click',e=>{e.stopPropagation();resetView();startLoop();});
 function pinchDistance(){const xy=Array.from(pointers.values());return Math.hypot(xy[0].x-xy[1].x,xy[0].y-xy[1].y);}
 canvas.addEventListener('pointerdown',e=>{
  if(!cached[active])return;
  canvas.setPointerCapture?.(e.pointerId);
  pointers.set(e.pointerId,{x:e.clientX,y:e.clientY});
  priorPinchDistance=pointers.size===2?pinchDistance():0;
 });
 canvas.addEventListener('pointermove',e=>{
  if(!cached[active]||!pointers.has(e.pointerId))return;
  const prev=pointers.get(e.pointerId);pointers.set(e.pointerId,{x:e.clientX,y:e.clientY});
  if(pointers.size===1){
   pivot.rotation.y+=(e.clientX-prev.x)*.009;
   pivot.rotation.x=T.MathUtils.clamp(pivot.rotation.x+(e.clientY-prev.y)*.005,-.5,.5);
  }else if(pointers.size===2){
   const next=pinchDistance();
   if(priorPinchDistance)targetZoom=T.MathUtils.clamp(targetZoom*priorPinchDistance/Math.max(1,next),3.35,9);
   priorPinchDistance=next;
  }
  cam.position.z=targetZoom;
 });
 const endPointer=e=>{pointers.delete(e.pointerId);priorPinchDistance=pointers.size===2?pinchDistance():0;};
 canvas.addEventListener('pointerup',endPointer);canvas.addEventListener('pointercancel',endPointer);
 canvas.addEventListener('lostpointercapture',endPointer);
 canvas.addEventListener('wheel',e=>{
  if(!cached[active])return;
  e.preventDefault();targetZoom=T.MathUtils.clamp(targetZoom*Math.exp(e.deltaY*.001),3.35,9);cam.position.z=targetZoom;
 },{passive:false});
 canvas.addEventListener('keydown',e=>{
  if(!cached[active])return;
  if(e.key==='ArrowLeft'){pivot.rotation.y-=.12;e.preventDefault();}
  else if(e.key==='ArrowRight'){pivot.rotation.y+=.12;e.preventDefault();}
  else if(e.key==='ArrowUp'){pivot.rotation.x=T.MathUtils.clamp(pivot.rotation.x-.1,-.5,.5);e.preventDefault();}
  else if(e.key==='ArrowDown'){pivot.rotation.x=T.MathUtils.clamp(pivot.rotation.x+.1,-.5,.5);e.preventDefault();}
  else if(e.key.toLowerCase()==='r'){resetView();e.preventDefault();}
 });
 if(typeof ResizeObserver!=='undefined')new ResizeObserver(()=>{if(isVisible())fitCanvas();}).observe(mount);
 else window.addEventListener('resize',fitCanvas);
})();
