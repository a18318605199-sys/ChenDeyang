import * as THREE from 'three';
import { EffectComposer } from 'three/addons/postprocessing/EffectComposer.js';
import { RenderPass } from 'three/addons/postprocessing/RenderPass.js';
import { BokehPass } from 'three/addons/postprocessing/BokehPass.js';
import { OutputPass } from 'three/addons/postprocessing/OutputPass.js';

// Level 2 bedroom cutscene uses the r160 module imports below.
// Level 3 has its own r147 renderer and loads matching legacy post-processing
// addons on demand; never mix the r160 addons with the r147 scene renderer.

const bedOverlay=document.getElementById('suisuiBedCutscene');
let bedCanvas=document.getElementById('suisuiBedCutsceneCanvas');
const bedFade=document.getElementById('suisuiBedCutsceneFade');
const wait=ms=>new Promise(resolve=>setTimeout(resolve,ms));
const clamp=(v,a=0,b=1)=>Math.max(a,Math.min(b,v));
const smooth=(a,b,x)=>{const t=clamp((x-a)/(b-a));return t*t*(3-2*t)};
const mix=(a,b,t)=>a+(b-a)*t;
let bedRenderer=null,bedComposer=null,bedScene=null,bedCamera=null,bedRAF=0,bedResize=null,activeBedState=null,skipBedCutscene=false;
const bedSkipButton=document.getElementById('suisuiBedCutsceneSkip');
if(bedSkipButton){
 bedSkipButton.addEventListener('click',event=>{
  event.preventDefault();event.stopPropagation();
  if(!window.__suisuiBedCutscenePlaying||!window.__suisuiBedCutsceneRunning)return;
  skipBedCutscene=true;bedSkipButton.disabled=true;bedSkipButton.textContent='SKIPPING…';
 });
}

function makeWoodTexture(){
 const c=document.createElement('canvas');c.width=512;c.height=512;const ctx=c.getContext('2d');
 ctx.fillStyle='#806044';ctx.fillRect(0,0,512,512);
 for(let i=0;i<95;i++){const y=Math.random()*512;ctx.strokeStyle=`rgba(${30+Math.random()*35|0},${18+Math.random()*24|0},${10+Math.random()*15|0},${.05+Math.random()*.13})`;ctx.lineWidth=.5+Math.random()*3;ctx.beginPath();ctx.moveTo(0,y);ctx.bezierCurveTo(130,y+(Math.random()-.5)*18,330,y+(Math.random()-.5)*16,512,y+(Math.random()-.5)*10);ctx.stroke()}
 const t=new THREE.CanvasTexture(c);t.colorSpace=THREE.SRGBColorSpace;t.wrapS=t.wrapT=THREE.RepeatWrapping;t.repeat.set(2,1);t.anisotropy=8;return t;
}
function makeFabricTexture(){
 const c=document.createElement('canvas');c.width=256;c.height=256;const x=c.getContext('2d');x.fillStyle='#31414a';x.fillRect(0,0,256,256);
 for(let i=0;i<256;i+=3){x.strokeStyle=i%6?'rgba(220,210,186,.08)':'rgba(9,18,22,.10)';x.beginPath();x.moveTo(i,0);x.lineTo(i,256);x.stroke();x.beginPath();x.moveTo(0,i);x.lineTo(256,i);x.stroke()}
 const t=new THREE.CanvasTexture(c);t.colorSpace=THREE.SRGBColorSpace;t.wrapS=t.wrapT=THREE.RepeatWrapping;t.repeat.set(2,2);t.anisotropy=8;return t;
}
// Fine grayscale relief maps give wood, plaster and woven cloth tactile response
// to grazing light without making the surfaces look noisy or artificially embossed.
function makeWoodReliefTexture(){
 const c=document.createElement('canvas');c.width=512;c.height=512;const x=c.getContext('2d');
 x.fillStyle='rgb(128,128,128)';x.fillRect(0,0,512,512);
 for(let i=0;i<185;i++){
  const y=Math.random()*512,alpha=.025+Math.random()*.075;
  x.strokeStyle=i%3===0?`rgba(236,236,236,${alpha})`:`rgba(30,30,30,${alpha})`;
  x.lineWidth=.35+Math.random()*1.3;x.beginPath();x.moveTo(0,y);
  x.bezierCurveTo(120,y+(Math.random()-.5)*10,330,y+(Math.random()-.5)*9,512,y+(Math.random()-.5)*7);x.stroke();
 }
 for(let i=0;i<7;i++){
  const px=Math.random()*512,py=Math.random()*512;
  x.strokeStyle='rgba(35,35,35,.10)';x.lineWidth=1.2;x.beginPath();x.ellipse(px,py,12+Math.random()*18,2+Math.random()*4,0,0,Math.PI*2);x.stroke();
 }
 const t=new THREE.CanvasTexture(c);t.wrapS=t.wrapT=THREE.RepeatWrapping;t.repeat.set(2,1);t.anisotropy=8;return t;
}
function makeFabricReliefTexture(){
 const c=document.createElement('canvas');c.width=256;c.height=256;const x=c.getContext('2d');
 x.fillStyle='rgb(128,128,128)';x.fillRect(0,0,256,256);
 for(let i=0;i<256;i+=2){
  x.strokeStyle=i%4===0?'rgba(238,238,238,.13)':'rgba(35,35,35,.12)';x.lineWidth=.7;
  x.beginPath();x.moveTo(i,0);x.lineTo(i,256);x.stroke();
  x.strokeStyle=i%4===0?'rgba(30,30,30,.12)':'rgba(238,238,238,.12)';
  x.beginPath();x.moveTo(0,i);x.lineTo(256,i);x.stroke();
 }
 const t=new THREE.CanvasTexture(c);t.wrapS=t.wrapT=THREE.RepeatWrapping;t.repeat.set(2,2);t.anisotropy=8;return t;
}
function makePlasterReliefTexture(){
 const c=document.createElement('canvas');c.width=256;c.height=256;const x=c.getContext('2d');
 const image=x.createImageData(256,256);
 for(let i=0;i<image.data.length;i+=4){const n=(Math.random()-.5)*13;const v=128+n;image.data[i]=v;image.data[i+1]=v;image.data[i+2]=v;image.data[i+3]=255;}
 x.putImageData(image,0,0);
 for(let i=0;i<140;i++){
  const r=2+Math.random()*10;x.fillStyle=Math.random()>.5?'rgba(238,238,238,.035)':'rgba(28,28,28,.03)';
  x.beginPath();x.arc(Math.random()*256,Math.random()*256,r,0,Math.PI*2);x.fill();
 }
 const t=new THREE.CanvasTexture(c);t.wrapS=t.wrapT=THREE.RepeatWrapping;t.repeat.set(3,2);t.anisotropy=8;return t;
}
function mat(color,roughness=.75,metalness=0,extra={}){return new THREE.MeshStandardMaterial({color,roughness,metalness,...extra})}
function physical(color,roughness=.3,extra={}){return new THREE.MeshPhysicalMaterial({color,roughness,metalness:0,clearcoat:.3,clearcoatRoughness:.25,...extra})}
// Give the Level-2 bedside Suisui Duck a brighter, more vivid glazed-ceramic finish
// without changing its shape or identity. Clone materials so the Level-1 model stays untouched.
function softenSuisuiDuckMaterials(root){
 root.traverse(node=>{
  if(!node.isMesh||!node.material)return;
  const softenOne=(source)=>{
   const material=source.clone();
   if(material.color&&material.color.isColor){
    const hsl={h:0,s:0,l:0};material.color.getHSL(hsl);
    material.color.setHSL(hsl.h,Math.min(1,hsl.s*1.12),THREE.MathUtils.clamp(hsl.l*1.025,.08,.94));
   }
   if('roughness' in material)material.roughness=Math.max(.40,material.roughness??.40);
   if('metalness' in material)material.metalness=Math.min(.04,material.metalness??0);
   if('clearcoat' in material)material.clearcoat=Math.min(.23,material.clearcoat??0);
   if(material.isMeshStandardMaterial||material.isMeshPhysicalMaterial||material.isMeshPhongMaterial||material.isMeshLambertMaterial){
    const previousOnBeforeCompile=material.onBeforeCompile;
    material.onBeforeCompile=function(shader,renderer){
     if(previousOnBeforeCompile)previousOnBeforeCompile.call(this,shader,renderer);
     shader.fragmentShader=shader.fragmentShader.replace('#include <color_fragment>',`#include <color_fragment>
float suisuiDuckLuma=dot(diffuseColor.rgb,vec3(0.299,0.587,0.114));
diffuseColor.rgb=mix(vec3(suisuiDuckLuma),diffuseColor.rgb,1.02);
diffuseColor.rgb*=vec3(1.0,1.0,1.0);`);
    };
    const previousKey=material.customProgramCacheKey?.bind(material);
    material.customProgramCacheKey=()=>`${previousKey?previousKey():'default'}|suisui-vivid-ceramic-v2`;
    material.needsUpdate=true;
   }
   return material;
  };
  node.material=Array.isArray(node.material)?node.material.map(softenOne):softenOne(node.material);
 });
}
function addBox(parent,name,size,position,material,opts={}){
 const mesh=new THREE.Mesh(new THREE.BoxGeometry(...size),material);mesh.name=name;mesh.position.set(...position);if(opts.rotation)mesh.rotation.set(...opts.rotation);mesh.castShadow=opts.castShadow!==false;mesh.receiveShadow=opts.receiveShadow!==false;parent.add(mesh);return mesh;
}
function addSphere(parent,name,scale,position,material,segments=32){
 const mesh=new THREE.Mesh(new THREE.SphereGeometry(1,segments,Math.max(16,segments>>1)),material);mesh.name=name;mesh.scale.set(...scale);mesh.position.set(...position);mesh.castShadow=true;mesh.receiveShadow=true;parent.add(mesh);return mesh;
}
function addCylinder(parent,name,rTop,rBottom,height,position,material,rotation=[0,0,0],segments=24){
 const mesh=new THREE.Mesh(new THREE.CylinderGeometry(rTop,rBottom,height,segments),material);mesh.name=name;mesh.position.set(...position);mesh.rotation.set(...rotation);mesh.castShadow=true;mesh.receiveShadow=true;parent.add(mesh);return mesh;
}

// Build the same Level-3 blue-robed Ming official locally in the Level-2
// r160 module. The original Level-3 builder is scoped inside the main page IIFE
// and is intentionally not called across that module boundary.
function createLevel3BlueOfficialForLevel2(fabricRelief){
 const person=new THREE.Group();
 person.name='Ming blue-robed court official · shared Level 3 model';
 const robe=new THREE.MeshPhysicalMaterial({
  color:'#263e58',bumpMap:fabricRelief,bumpScale:.006,roughness:.68,metalness:0,
  sheen:.26,sheenColor:new THREE.Color('#e7ddc5'),sheenRoughness:.68,side:THREE.DoubleSide
 });
 const robeDark=new THREE.MeshPhysicalMaterial({
  color:'#263d3c',bumpMap:fabricRelief,bumpScale:.006,roughness:.78,metalness:0,
  sheen:.26,sheenColor:new THREE.Color('#e7ddc5'),sheenRoughness:.68,side:THREE.DoubleSide
 });
 const skin=physical('#c99f7c',.70),hair=mat('#191918',.92),trim=mat('#a68a5d',.46,.42);
 const dark=mat('#211e19',.96),plaque=mat('#245e54',.42);
 const gold=physical('#d0ad68',.35,{metalness:.72,clearcoat:.16,clearcoatRoughness:.24});
 const greenBeam=physical('#315f52',.43,{metalness:0,clearcoat:.48,clearcoatRoughness:.28});
 const rod=(parent,name,a,b,radius,material)=>{
  const av=new THREE.Vector3(...a),bv=new THREE.Vector3(...b),delta=bv.clone().sub(av);
  const mesh=new THREE.Mesh(new THREE.CylinderGeometry(radius,radius,delta.length(),10),material);
  mesh.name=name;mesh.position.copy(av.add(bv).multiplyScalar(.5));
  mesh.quaternion.setFromUnitVectors(new THREE.Vector3(0,1,0),delta.normalize());
  mesh.castShadow=true;mesh.receiveShadow=true;parent.add(mesh);return mesh;
 };
 const curveRod=(parent,name,points,radius,material,segments=32)=>{
  const curve=new THREE.CatmullRomCurve3(points.map(p=>new THREE.Vector3(p[0],p[1],p[2])));
  const mesh=new THREE.Mesh(new THREE.TubeGeometry(curve,segments,radius,7,false),material);
  mesh.name=name;mesh.castShadow=true;mesh.receiveShadow=true;parent.add(mesh);return mesh;
 };
 const torso=addSphere(person,'Ceremonial robe body',[.38,.66,.30],[0,1.00,0],robe,36);
 addSphere(person,'Long robe skirt',[.48,.54,.36],[0,.48,0],robeDark,36);
 addBox(person,'Gilded robe front panel',[.30,.84,.045],[0,.88,.34],trim);
 addSphere(person,'Robe shoulder left',[.24,.21,.24],[-.29,1.43,0],robe,24);
 addSphere(person,'Robe shoulder right',[.24,.21,.24],[.29,1.43,0],robe,24);
 const sleeveL=addSphere(person,'Ceremonial sleeve left',[.19,.43,.20],[-.45,1.10,.03],robe,24);sleeveL.rotation.z=-.35;
 const sleeveR=addSphere(person,'Ceremonial sleeve right',[.19,.43,.20],[.45,1.10,.03],robe,24);sleeveR.rotation.z=.35;
 addSphere(person,'Left hand',[.075,.11,.07],[-.49,.78,.11],skin,18);
 addSphere(person,'Right hand',[.075,.11,.07],[.49,.78,.11],skin,18);
 addSphere(person,'Face',[.205,.25,.20],[0,1.78,.015],skin,40);
 addSphere(person,'Hair cap',[.21,.10,.21],[0,1.96,-.01],hair,32);
 for(const sx of [-1,1]){
  addSphere(person,'Face eye',[.026,.025,.018],[sx*.073,1.80,.198],hair,14);
  rod(person,'Fine embroidered robe seam',[sx*.12,.62,.34],[sx*.16,1.48,.27],.010,trim);
 }
 // Ming civil-official collar and crossed inner lapels.
 const officialCollar=new THREE.Mesh(new THREE.TorusGeometry(.195,.031,10,40),mat('#6b2e29',.50));
 officialCollar.rotation.x=Math.PI/2;officialCollar.position.set(0,1.59,.015);person.add(officialCollar);
 curveRod(person,'Crossed inner collar left',[[-.17,1.62,.235],[-.08,1.53,.315],[0,1.47,.34]],.018,mat('#d0c9ba',.94),14);
 curveRod(person,'Crossed inner collar right',[[.17,1.62,.235],[.08,1.53,.315],[0,1.47,.34]],.018,mat('#d0c9ba',.94),14);
 rod(person,'Official robe crossing sash',[-.18,1.47,.285],[.18,.84,.355],.026,trim);
 rod(person,'Official robe front placket',[0,1.47,.355],[0,.57,.405],.012,trim);
 for(const sx of [-1,1]){
  const cuff=addSphere(person,'Wide official sleeve cuff '+sx,[.215,.105,.205],[sx*.49,.80,.10],robeDark,20);
  cuff.rotation.z=-sx*.30;
  curveRod(person,'Sleeve cuff embroidered edge '+sx,[
   [sx*.34,.91,.235],[sx*.48,.94,.255],[sx*.62,.88,.22],[sx*.66,.78,.18]
  ],.012,trim,16);
  curveRod(person,'Sleeve seam embroidery '+sx,[
   [sx*.34,1.42,.18],[sx*.46,1.28,.20],[sx*.56,1.08,.20]
  ],.009,trim,14);
 }
 // Square bird-rank badge, duplicated on the back, matching the Level-3 model.
 const badgeFront=new THREE.Group();badgeFront.name='Ming civil official bird rank badge, front';
 badgeFront.position.set(0,1.285,.374);person.add(badgeFront);
 addBox(badgeFront,'Rank badge dark silk ground',[.285,.30,.028],[0,0,0],dark);
 addBox(badgeFront,'Rank badge gilt inner field',[.247,.262,.012],[0,0,.021],plaque);
 const frameZ=.030;
 for(const [x,y,w,h] of [[0,.143,.27,.012],[0,-.143,.27,.012],[-.137,0,.012,.28],[.137,0,.012,.28]])
  addBox(badgeFront,'Rank badge gilt border',[w,h,.012],[x,y,frameZ],gold);
 curveRod(badgeFront,'Embroidered bird wing',[
  [-.095,-.005,.043],[-.055,.060,.043],[.012,.078,.043],[.082,.032,.043],[.105,-.015,.043]
 ],.014,gold,18);
 curveRod(badgeFront,'Embroidered bird body and tail',[
  [-.07,-.025,.045],[-.015,-.045,.045],[.055,-.025,.045],[.09,-.075,.045]
 ],.013,gold,14);
 addSphere(badgeFront,'Embroidered bird head',[.035,.031,.018],[.083,.047,.05],gold,12);
 rod(badgeFront,'Embroidered bird beak',[.095,.052,.05],[.132,.045,.05],.006,gold);
 const badgeBack=badgeFront.clone(true);badgeBack.name='Ming civil official bird rank badge, back';
 badgeBack.position.set(0,1.285,-.374);badgeBack.rotation.y=Math.PI;person.add(badgeBack);
 // Formal jade-toned belt, pendant and gilt hem.
 const beltMat=physical('#345e58',.42,{metalness:.02,clearcoat:.18,clearcoatRoughness:.38});
 const waistBand=new THREE.Mesh(new THREE.TorusGeometry(.295,.043,10,40),beltMat);
 waistBand.rotation.x=Math.PI/2;waistBand.position.set(0,1.02,.005);waistBand.scale.set(1.12,.88,1);waistBand.castShadow=true;person.add(waistBand);
 addBox(person,'Official belt gilt clasp',[.145,.12,.045],[0,1.02,.342],gold);
 addBox(person,'Official belt jade inset',[.075,.065,.018],[0,1.02,.369],greenBeam);
 const pendant=addSphere(person,'Official belt jade pendant',[.07,.13,.045],[.19,.88,.30],greenBeam,18);pendant.rotation.z=-.18;
 const hem=new THREE.Mesh(new THREE.TorusGeometry(.405,.027,8,40),trim);
 hem.rotation.x=Math.PI/2;hem.position.set(0,.205,0);hem.scale.set(1.10,.88,1);hem.castShadow=true;person.add(hem);
 // The black gauze Ming wushamao is integral to the figure and stays on throughout.
 addCylinder(person,'Wushamao lower rim',.218,.226,.065,[0,1.985,0],hair,[0,0,0],32);
 addCylinder(person,'Wushamao raised crown',.178,.192,.19,[0,2.105,-.01],hair,[0,0,0],28);
 addSphere(person,'Wushamao domed crown top',[.18,.035,.19],[0,2.207,-.01],hair,24);
 addBox(person,'Wushamao front brow band',[.29,.045,.035],[0,2.04,.175],dark);
 for(const sx of [-1,1]){
  const wing=addBox(person,'Wushamao horizontal side wing '+sx,[.70,.045,.075],[sx*.49,2.055,-.015],hair);
  wing.rotation.z=-sx*.018;
  curveRod(person,'Wushamao wing silk piping '+sx,[[sx*.17,2.084,-.015],[sx*.48,2.085,-.015],[sx*.80,2.072,-.015]],.006,trim,12);
 }
 addSphere(person,'Official hat front knot',[.035,.035,.025],[0,2.12,.194],trim,12);
 for(const sx of [-1,1]){
  addSphere(person,'Official eyebrow '+sx,[.055,.014,.014],[sx*.073,1.845,.205],hair,12);
  addSphere(person,'Official moustache '+sx,[.060,.022,.022],[sx*.050,1.704,.198],hair,12);
  addBox(person,'Black official shoe '+sx,[.17,.075,.28],[sx*.13,.075,.075],hair);
 }
 addSphere(person,'Official short goatee',[.035,.060,.025],[0,1.675,.19],hair,12);
 person.scale.setScalar(.78);
 person.rotation.set(0,0,0);
 person.traverse(node=>{if(node.isMesh){node.castShadow=true;node.receiveShadow=true;}});
 return {person,torso};
}

function makeSuisuiDuck(){
 // Match the ritual-room duck silhouette and its cream/celadon ceramic finish.
 const g=new THREE.Group();g.name='Suisui Duck · porcelain incense vessel';
 const ceramic=physical('#e4c77d',.32,{clearcoat:.34});
 const light=physical('#f3e5c5',.29,{clearcoat:.3});
 const glaze=physical('#a5b9b7',.25,{clearcoat:.42});
 const beak=physical('#bf7b4c',.38,{clearcoat:.16});
 const eye=mat('#242d27',.2);
 let m=addSphere(g,'Rounded ceramic body',[.567,.356,.443],[0,.43,0],ceramic,64);
 m=addSphere(g,'Celadon glazed belly',[.54,.106,.345],[0,.17,0],glaze,64);
 m=new THREE.Mesh(new THREE.CylinderGeometry(.19,.27,.56,48,4),light);m.position.set(-.08,.78,.02);m.rotation.z=-.1;m.castShadow=true;m.receiveShadow=true;g.add(m);
 addSphere(g,'Duck head',[.29,.29,.29],[-.12,1.06,.03],light,56);
 m=addSphere(g,'Glazed beak',[.1875,.069,.109],[.18,1.025,.04],beak,40);m.rotation.z=.05;
 for(const side of [-1,1]){
  addSphere(g,'Eye',[.045,.045,.045],[-.08,1.14,side*.245],eye,24);
  const ring=new THREE.Mesh(new THREE.TorusGeometry(.067,.018,16,48),glaze);ring.position.set(-.08,1.14,side*.25);ring.scale.set(1,1,.7);g.add(ring);
 }
 g.traverse(o=>{if(o.isMesh){o.castShadow=true;o.receiveShadow=true}});
 return g;
}

function makeSmokeSystem(scene,duck){
 const count=108,positions=new Float32Array(count*3),sizes=new Float32Array(count),opacities=new Float32Array(count);
 const geometry=new THREE.BufferGeometry();geometry.setAttribute('position',new THREE.BufferAttribute(positions,3));geometry.setAttribute('aSize',new THREE.BufferAttribute(sizes,1));geometry.setAttribute('aOpacity',new THREE.BufferAttribute(opacities,1));
 const material=new THREE.ShaderMaterial({transparent:true,depthWrite:false,blending:THREE.NormalBlending,uniforms:{uPixelRatio:{value:Math.min(devicePixelRatio||1,1.6)}},vertexShader:`
  attribute float aSize;attribute float aOpacity;varying float vOpacity;uniform float uPixelRatio;
  void main(){vOpacity=aOpacity;vec4 mv=modelViewMatrix*vec4(position,1.0);gl_Position=projectionMatrix*mv;gl_PointSize=aSize*uPixelRatio*(260.0/max(1.0,-mv.z));}
 `,fragmentShader:`
  varying float vOpacity;
  void main(){vec2 p=gl_PointCoord-0.5;float r=length(p);float edge=1.0-smoothstep(0.13,0.50,r);float wisps=0.78+0.22*sin((p.x+p.y)*24.0+sin(p.y*18.0));float alpha=edge*wisps*vOpacity; if(alpha<0.006)discard;gl_FragColor=vec4(vec3(0.91,0.91,0.88),alpha);}
 `});
 const points=new THREE.Points(geometry,material);points.frustumCulled=false;points.renderOrder=5;scene.add(points);
 const particles=Array.from({length:count},()=>({age:10,life:3.1,x:0,y:0,z:0,vx:0,vy:0,vz:0,size:0,seed:Math.random()*9}));
 let cursor=0,spawn=0;const mouthData=duck.userData?.smokeMouth;const mouth=new THREE.Vector3(mouthData?.x??.22,mouthData?.y??1.04,mouthData?.z??.04);
 function update(dt,time,nightAmount=1){
  const smokeLevel=clamp(nightAmount,0,1);
  // Emit a steady but delicate plume only while the room is in its night phase.
  if(smokeLevel>.01){
   spawn+=dt*smokeLevel;
   while(spawn>.105){spawn-=.105;const p=particles[cursor++%count];duck.updateMatrixWorld(true);const origin=duck.localToWorld(mouth.clone());p.age=0;p.life=3.0+Math.random()*1.25;p.x=origin.x+(Math.random()-.5)*.022;p.y=origin.y+(Math.random()-.5)*.018;p.z=origin.z+(Math.random()-.5)*.022;p.vx=(Math.random()-.5)*.035;p.vy=.17+Math.random()*.075;p.vz=(Math.random()-.5)*.028;p.size=.095+Math.random()*.075;p.seed=Math.random()*Math.PI*2;}
  }else{spawn=0;}
  for(let i=0;i<count;i++){const p=particles[i];if(p.age<p.life){p.age+=dt;p.x+=p.vx*dt+Math.sin(time*1.15+p.seed)*.014*dt;p.y+=p.vy*dt;p.z+=p.vz*dt+Math.cos(time*.9+p.seed)*.011*dt;p.vx+=Math.sin(time*.8+p.seed)*.008*dt;const k=clamp(1-p.age/p.life);positions[i*3]=p.x;positions[i*3+1]=p.y;positions[i*3+2]=p.z;sizes[i]=p.size*(1+(1-k)*2.6);opacities[i]=k*k*.62*smokeLevel;}else{opacities[i]=0;sizes[i]=0;}}
  geometry.attributes.position.needsUpdate=true;geometry.attributes.aSize.needsUpdate=true;geometry.attributes.aOpacity.needsUpdate=true;
 }
 function dispose(){geometry.dispose();material.dispose();scene.remove(points)}
 return {update,dispose};
}

function makeRoom(){
 const scene=new THREE.Scene();scene.background=new THREE.Color('#101a2c');scene.fog=new THREE.Fog('#111827',11,24);
 const woodMap=makeWoodTexture(),fabricMap=makeFabricTexture();
 const woodRelief=makeWoodReliefTexture(),fabricRelief=makeFabricReliefTexture(),plasterRelief=makePlasterReliefTexture();
 const wood=mat('#805b3a',.68,0,{map:woodMap,bumpMap:woodRelief,bumpScale:.013,roughnessMap:woodRelief});
 const woodDark=mat('#3d2a20',.72,0,{map:woodMap,bumpMap:woodRelief,bumpScale:.010,roughnessMap:woodRelief});
 const woodLight=mat('#a27a50',.60,0,{map:woodMap,bumpMap:woodRelief,bumpScale:.010,roughnessMap:woodRelief});
 const brass=new THREE.MeshPhysicalMaterial({color:'#a9824f',roughness:.38,metalness:.68,clearcoat:.16,clearcoatRoughness:.32});
 const plaster=mat('#c3b39a',.96,0,{bumpMap:plasterRelief,bumpScale:.008,roughnessMap:plasterRelief});
 const floorMat=mat('#5c4734',.86,0,{map:woodMap,bumpMap:woodRelief,bumpScale:.017,roughnessMap:woodRelief});
 const fabric=mat('#6d3940',.94,0,{map:fabricMap,bumpMap:fabricRelief,bumpScale:.009,roughnessMap:fabricRelief});
 const blanketMat=mat('#425761',.97,0,{map:fabricMap,bumpMap:fabricRelief,bumpScale:.010,roughnessMap:fabricRelief});
 const pillowMat=mat('#d7c8a9',.96,0,{map:fabricMap,bumpMap:fabricRelief,bumpScale:.008,roughnessMap:fabricRelief});
 const floor=new THREE.Mesh(new THREE.BoxGeometry(10.68,.12,7.18),floorMat);floor.name='Full timber floor slab · continuous to all four walls';floor.position.y=-.06;floor.receiveShadow=true;scene.add(floor);
 // A much wider traditional back window, built as a real opening in the wall.
 // The pair of lattice leaves is hinged at the sides and swung outward, like an old Chinese casement window.
 const wallZ=-3.5;
 const windowCenterX=.65, windowWidth=4.40, windowBottom=1.34, windowTop=4.30;
 const windowHeight=windowTop-windowBottom, windowMidY=(windowBottom+windowTop)*.5;
 const windowLeft=windowCenterX-windowWidth*.5, windowRight=windowCenterX+windowWidth*.5;
 addBox(scene,'Back wall left · wide window surround',[windowLeft+5.25,4.8,.18],[(-5.25+windowLeft)*.5,2.40,wallZ],plaster,{castShadow:false});
 addBox(scene,'Back wall right · wide window surround',[5.25-windowRight,4.8,.18],[(5.25+windowRight)*.5,2.40,wallZ],plaster,{castShadow:false});
 addBox(scene,'Wall below large window',[windowWidth,windowBottom,.18],[windowCenterX,windowBottom*.5,wallZ],plaster,{castShadow:false});
 addBox(scene,'Wall above large window',[windowWidth,4.8-windowTop,.18],[windowCenterX,(4.8+windowTop)*.5,wallZ],plaster,{castShadow:false});
 addBox(scene,'Back wall left window reveal',[.16,windowHeight,.24],[windowLeft+.08,windowMidY,wallZ],woodDark,{castShadow:false});
 addBox(scene,'Back wall right window reveal',[.16,windowHeight,.24],[windowRight-.08,windowMidY,wallZ],woodDark,{castShadow:false});
 addBox(scene,'Back wall upper window reveal',[windowWidth,.16,.24],[windowCenterX,windowTop-.08,wallZ],woodDark,{castShadow:false});
 addBox(scene,'Deep carved window sill',[windowWidth+.24,.16,.42],[windowCenterX,windowBottom+.02,wallZ+.02],woodLight);
 // The exterior sky shader also paints layered mountain silhouettes, distant water and night stars.
 const skyMat=new THREE.ShaderMaterial({uniforms:{uDay:{value:0}},vertexShader:'varying vec2 vUv;void main(){vUv=uv;gl_Position=projectionMatrix*modelViewMatrix*vec4(position,1.0);}',fragmentShader:`
  varying vec2 vUv;uniform float uDay;
  float hash21(vec2 p){return fract(sin(dot(p,vec2(127.1,311.7)))*43758.5453);}
  void main(){
   vec3 nightSky=vec3(.0025,.0045,.010),daySky=vec3(.39,.54,.63),dawnSky=vec3(.73,.48,.36);
   vec3 base=mix(nightSky,daySky,uDay);
   float horizonGlow=exp(-pow((vUv.y-.43)*3.2,2.0))*exp(-pow((vUv.x-.72)*2.0,2.0));
   float twilight=smoothstep(.015,.20,uDay)*(1.0-smoothstep(.30,.68,uDay));
   base=mix(base,dawnSky,horizonGlow*twilight*.28);
   base=mix(base,vec3(.52,.76,.91),smoothstep(.55,1.0,vUv.y)*.22*uDay);
   float starSeed=hash21(floor(vUv*vec2(92.0,55.0)));
   float stars=step(.993,starSeed)*(1.0-smoothstep(.32,.58,vUv.y))*(1.0-uDay);
   base+=vec3(.70,.80,1.0)*stars*.80;
   float farRidge=.43+.065*sin(vUv.x*8.2+.5)+.035*sin(vUv.x*18.0);
   float nearRidge=.325+.050*sin(vUv.x*10.8+1.4)+.025*sin(vUv.x*24.0);
   vec3 farMountain=mix(vec3(.010,.016,.028),vec3(.39,.49,.50),uDay);
   vec3 nearMountain=mix(vec3(.005,.010,.018),vec3(.23,.34,.31),uDay);
   float farMask=smoothstep(.16,.19,vUv.y)*(1.0-smoothstep(farRidge-.008,farRidge+.008,vUv.y));
   float nearMask=smoothstep(.16,.19,vUv.y)*(1.0-smoothstep(nearRidge-.008,nearRidge+.008,vUv.y));
   base=mix(base,farMountain,farMask);
   base=mix(base,nearMountain,nearMask);
   float waterMask=1.0-smoothstep(.155,.205,vUv.y);
   vec3 nightWater=vec3(.004,.010,.020),dayWater=vec3(.25,.40,.46);
   vec3 water=mix(nightWater,dayWater,uDay);
   float ripple=sin(vUv.x*100.0+vUv.y*53.0)*.018+sin(vUv.x*39.0-vUv.y*72.0)*.012;
   water+=vec3(ripple*.18,ripple*.28,ripple*.42)*(0.18+0.82*uDay);
   base=mix(base,water,waterMask);
   gl_FragColor=vec4(base,1.0);
  }
 `,side:THREE.DoubleSide});
 const sky=new THREE.Mesh(new THREE.PlaneGeometry(windowWidth-.08,windowHeight-.08),skyMat);
 sky.name='Wide open window exterior · mountain water night sky';sky.position.set(windowCenterX,windowMidY,-9.55);scene.add(sky);
 const windowFrame=woodDark;
 addBox(scene,'Large window left jamb',[.13,windowHeight+.12,.18],[windowLeft,windowMidY,wallZ-.01],windowFrame);
 addBox(scene,'Large window right jamb',[.13,windowHeight+.12,.18],[windowRight,windowMidY,wallZ-.01],windowFrame);
 addBox(scene,'Large window top rail',[windowWidth+.14,.14,.18],[windowCenterX,windowTop,wallZ-.01],windowFrame);
 addBox(scene,'Large window lower rail',[windowWidth+.10,.10,.18],[windowCenterX,windowBottom+.15,wallZ-.01],windowFrame);
 // Carved brackets and brass hinge plates make the opening read as a traditional timber window.
 for(const x of [windowLeft+.18,windowRight-.18]){
  addBox(scene,'Window carved corner bracket',[.26,.10,.22],[x,windowTop-.18,wallZ+.02],woodLight);
  for(const y of [windowBottom+.42,windowTop-.42])addBox(scene,'Window brass hinge plate',[.07,.18,.035],[x,y,wallZ+.105],brass);
 }
 // Two outward-opening lattice leaves. Their thin rails preserve the view of the landscape when open.
 const shutterWidth=windowWidth*.5-.08,shutterHeight=windowHeight-.24;
 function makeOpenShutter(name,hingeX,side){
  const pivot=new THREE.Group();pivot.name=name+' · outward hinge pivot';
  pivot.position.set(hingeX,windowBottom+.12,wallZ-.13);pivot.rotation.y=0;scene.add(pivot);
  const cx=side<0?shutterWidth*.5:-shutterWidth*.5;
  const z=.0;
  addBox(pivot,name+' outer vertical stile',[.075,shutterHeight,.09],[cx+side*(shutterWidth*.5-.035),shutterHeight*.5,z],woodDark);
  addBox(pivot,name+' hinge stile',[.085,shutterHeight,.10],[side*.035,shutterHeight*.5,z],woodDark);
  addBox(pivot,name+' top rail',[shutterWidth,.075,.10],[cx,shutterHeight-.035,z],woodDark);
  addBox(pivot,name+' bottom rail',[shutterWidth,.075,.10],[cx,.035,z],woodDark);
  for(let i=1;i<=4;i++){
   const x=side*(.12+i*(shutterWidth-.24)/5);
   addBox(pivot,name+' vertical lattice bar',[.034,shutterHeight-.15,.045],[x,shutterHeight*.5,z+.015],woodLight,{castShadow:false});
  }
  for(let i=1;i<=4;i++){
   const y=i*shutterHeight/5;
   addBox(pivot,name+' horizontal lattice bar',[shutterWidth-.12,.034,.045],[cx,y,z+.018],woodLight,{castShadow:false});
  }
  // Keep the closed lattice leaves visually clean: omit the thin diagonal brass brace
  // that previously read as a loose wire across each side of the window.
  return pivot;
 }
 const leftShutter=makeOpenShutter('Left outward-opening lattice shutter',windowLeft+.04,-1);
 const rightShutter=makeOpenShutter('Right outward-opening lattice shutter',windowRight-.04,1);
 // Exterior landscape: layered three-dimensional ridges, a reflective stream, flowering trees and shrubs.
 function makeMountain(name,points,z,material){
  const shape=new THREE.Shape();shape.moveTo(points[0][0],points[0][1]);
  for(let i=1;i<points.length;i++)shape.lineTo(points[i][0],points[i][1]);
  shape.lineTo(points[points.length-1][0],0);shape.lineTo(points[0][0],0);shape.closePath();
  const mesh=new THREE.Mesh(new THREE.ShapeGeometry(shape,32),material);mesh.name=name;mesh.position.set(windowCenterX,1.43,z);mesh.material.side=THREE.DoubleSide;scene.add(mesh);return mesh;
 }
 const farMountainMat=new THREE.MeshBasicMaterial({color:'#253b59',side:THREE.DoubleSide});
 const nearMountainMat=new THREE.MeshBasicMaterial({color:'#172b3b',side:THREE.DoubleSide});
 makeMountain('Distant layered mountain ridge',[
  [-2.9,.18],[-2.45,.88],[-1.92,.52],[-1.22,1.28],[-.68,.76],[.05,1.12],[.62,.70],[1.25,1.18],[1.86,.60],[2.35,.96],[2.9,.32]
 ],-9.15,farMountainMat);
 makeMountain('Near mountain foothills',[
  [-2.9,.12],[-2.38,.42],[-1.72,.26],[-1.08,.70],[-.48,.38],[.35,.62],[1.0,.31],[1.72,.66],[2.24,.28],[2.9,.45]
 ],-8.72,nearMountainMat);
 const waterMat=new THREE.MeshPhysicalMaterial({color:'#1d3b56',roughness:.34,metalness:.035,clearcoat:.22,clearcoatRoughness:.24});
 const exteriorWater=new THREE.Mesh(new THREE.PlaneGeometry(5.8,3.8),waterMat);exteriorWater.name='Exterior river or lake visible below the mountains';exteriorWater.rotation.x=-Math.PI/2;exteriorWater.position.set(windowCenterX,1.47,-7.35);exteriorWater.receiveShadow=true;scene.add(exteriorWater);
 const rippleMat=new THREE.MeshBasicMaterial({color:'#9fbac0',transparent:true,opacity:.22,depthWrite:false});
 for(let i=0;i<8;i++){
  const ripple=new THREE.Mesh(new THREE.BoxGeometry(.28+(i%3)*.12,.006,.012),rippleMat);
  ripple.name='Soft water ripple';ripple.position.set(-1.25+(i%4)*1.05,1.485,-6.25-Math.floor(i/4)*.65);scene.add(ripple);
 }
 const barkMat=new THREE.MeshStandardMaterial({color:'#59412f',roughness:.92,bumpMap:woodRelief,bumpScale:.009});
 const foliageMat=new THREE.MeshPhysicalMaterial({color:'#1d382d',roughness:.88,clearcoat:.08,clearcoatRoughness:.72});
 const blossomMat=new THREE.MeshPhysicalMaterial({color:'#b87985',roughness:.76,clearcoat:.12,clearcoatRoughness:.46});
 const flowerCenterMat=new THREE.MeshStandardMaterial({color:'#dfc27b',roughness:.62});
 function addFlower(parent,x,y,z,scale=1){
  for(let k=0;k<5;k++){
   const a=k*Math.PI*2/5;
   addSphere(parent,'Soft flower petal',[.052*scale,.032*scale,.026*scale],[x+Math.cos(a)*.055*scale,y+Math.sin(a)*.055*scale,z],blossomMat,12);
  }
  addSphere(parent,'Flower golden centre',[.027*scale,.027*scale,.028*scale],[x,y,z+.012],flowerCenterMat,12);
 }
 function addExteriorTree(name,x,z,flowering=false){
  const tree=new THREE.Group();tree.name=name;tree.position.set(x,1.46,z);scene.add(tree);
  addCylinder(tree,name+' trunk',.075,.105,1.22,[0,.61,0],barkMat,[0,0,0],14);
  const b1=addCylinder(tree,name+' left branch',.025,.045,.78,[-.24,1.25,0],barkMat);b1.rotation.z=-.57;
  const b2=addCylinder(tree,name+' right branch',.022,.04,.72,[.25,1.30,0],barkMat);b2.rotation.z=.52;
  const b3=addCylinder(tree,name+' upper branch',.018,.03,.58,[.02,1.48,0],barkMat);b3.rotation.z=-.12;
  for(const [lx,ly,lz,sx,sy,sz] of [[-.34,1.50,0,.43,.34,.34],[.28,1.62,-.02,.47,.36,.38],[0,1.88,0,.46,.38,.39],[-.02,2.08,.03,.31,.28,.30]]){
   addSphere(tree,name+' foliage cluster',[sx,sy,sz],[lx,ly,lz],foliageMat,20);
  }
  if(flowering){
   const flowers=[[-.52,1.70,.20],[-.35,2.03,.16],[-.05,2.18,.15],[.30,2.0,.18],[.49,1.77,.15],[.22,1.60,.19],[-.18,1.60,.20]];
   for(const p of flowers)addFlower(tree,p[0],p[1],p[2],.82);
  }
  return tree;
 }
 // The old tree on the left side of the window is intentionally absent.
 // Keep only the flowering tree beyond the right side of the window.
 addExteriorTree('Flowering tree beyond the right side of the window',2.23,-6.40,true);
 // Small flowering shrubs sit along the far bank, adding flowers without blocking the central view.
 for(const x of [-.76,.0,1.63,2.56]){
  addSphere(scene,'Exterior flowering shrub',[.32,.18,.25],[x,1.62,-6.65],foliageMat,16);
  addFlower(scene,x-.10,1.78,-6.62,.62);addFlower(scene,x+.12,1.80,-6.59,.58);
 }
 // The sun and moon are real scene objects, not painted symbols, and fade with the same day/night value.
 const sunGlow=new THREE.Mesh(new THREE.SphereGeometry(.30,28,20),new THREE.MeshBasicMaterial({color:'#ffd88a',transparent:true,opacity:0,depthWrite:false}));
 sunGlow.name='Daytime sun glow outside the window';sunGlow.position.set(1.78,3.72,-9.34);scene.add(sunGlow);
 const sunDisc=new THREE.Mesh(new THREE.SphereGeometry(.17,32,24),new THREE.MeshBasicMaterial({color:'#fff0b3',transparent:true,opacity:0,depthWrite:false}));
 sunDisc.name='Sun visible in daytime';sunDisc.position.set(1.78,3.72,-9.30);scene.add(sunDisc);
 const moonDisc=new THREE.Mesh(new THREE.SphereGeometry(.18,32,24),new THREE.MeshBasicMaterial({color:'#dce7f4',transparent:true,opacity:0,depthWrite:false}));
 moonDisc.name='Moon visible at night';moonDisc.position.set(-.40,3.70,-9.29);scene.add(moonDisc);
 const exteriorMaterials={farMountain:farMountainMat,nearMountain:nearMountainMat,water:waterMat,bark:barkMat,foliage:foliageMat,blossom:blossomMat,flowerCenter:flowerCenterMat};
 const exteriorDayColors={farMountain:new THREE.Color('#899ba2'),nearMountain:new THREE.Color('#526b67'),water:new THREE.Color('#547f93'),bark:new THREE.Color('#76523a'),foliage:new THREE.Color('#557442'),blossom:new THREE.Color('#e6a6ae'),flowerCenter:new THREE.Color('#f0d17a')};
 const exteriorNightColors={farMountain:new THREE.Color('#1d304b'),nearMountain:new THREE.Color('#111f32'),water:new THREE.Color('#10243c'),bark:new THREE.Color('#2c2932'),foliage:new THREE.Color('#142a2a'),blossom:new THREE.Color('#655365'),flowerCenter:new THREE.Color('#8c7955')};
 // Keep the landscape data together for the shared cutscene clock.
 const exterior={sunGlow,sunDisc,moonDisc,materials:exteriorMaterials,dayColors:exteriorDayColors,nightColors:exteriorNightColors,leftShutter,rightShutter};
 // The camera-facing right wall is a complete wall with a broad, OPEN landscape window.
 // The wall remains solid around the opening; the paired lattice leaves are swung outward.
 const sideWindowCenterZ=-.50, sideWindowWidth=4.40, sideWindowBottom=1.34, sideWindowTop=4.30;
 const sideWindowHeight=sideWindowTop-sideWindowBottom, sideWindowMidY=(sideWindowBottom+sideWindowTop)*.5;
 const sideWindowNearZ=sideWindowCenterZ-sideWindowWidth*.5, sideWindowFarZ=sideWindowCenterZ+sideWindowWidth*.5;
 addBox(scene,'Right wall rear pier',[.18,4.8,sideWindowNearZ+3.50],[5.25,2.40,(-3.50+sideWindowNearZ)*.5],plaster,{castShadow:false});
 addBox(scene,'Right wall front pier',[.18,4.8,3.50-sideWindowFarZ],[5.25,2.40,(3.50+sideWindowFarZ)*.5],plaster,{castShadow:false});
 addBox(scene,'Right wall below side window',[.18,sideWindowBottom,sideWindowWidth],[5.25,sideWindowBottom*.5,sideWindowCenterZ],plaster,{castShadow:false});
 addBox(scene,'Right wall above side window',[.18,4.8-sideWindowTop,sideWindowWidth],[5.25,(4.8+sideWindowTop)*.5,sideWindowCenterZ],plaster,{castShadow:false});
 // A clean sky backdrop sits far beyond the landscape, rather than directly behind the window.
 // This lets the separate trees, flowers, grass, river and mountain meshes read as distinct objects.
 const sideSkyMat=new THREE.ShaderMaterial({uniforms:{uDay:{value:0}},vertexShader:'varying vec2 vUv;void main(){vUv=uv;gl_Position=projectionMatrix*modelViewMatrix*vec4(position,1.0);}',fragmentShader:`
  varying vec2 vUv;uniform float uDay;
  float hash21(vec2 p){return fract(sin(dot(p,vec2(127.1,311.7)))*43758.5453);}
  void main(){
   vec3 night=vec3(.002,.004,.010),day=vec3(.42,.56,.64),dawn=vec3(.72,.47,.35);
   vec3 sky=mix(night,day,uDay);
   float horizon=exp(-pow((vUv.y-.30)*3.1,2.0));
   float twilight=smoothstep(.015,.20,uDay)*(1.0-smoothstep(.30,.68,uDay));
   sky=mix(sky,dawn,horizon*twilight*.24);
   sky=mix(sky,vec3(.72,.84,.91),smoothstep(.58,1.0,vUv.y)*.20*uDay);
   float stars=step(.994,hash21(floor(vUv*vec2(120.0,72.0))))*(1.0-smoothstep(.18,.62,vUv.y))*(1.0-uDay);
   sky+=vec3(.48,.58,.72)*stars*.48;
   gl_FragColor=vec4(sky,1.0);
  }
 `,side:THREE.DoubleSide});
 const sideSky=new THREE.Mesh(new THREE.PlaneGeometry((sideWindowWidth-.08)*3.5,(sideWindowHeight-.08)*3.5),sideSkyMat);
 sideSky.name='Open camera-facing window · clear day and night sky backdrop';sideSky.position.set(20.0,sideWindowMidY,sideWindowCenterZ);sideSky.rotation.y=-Math.PI/2;scene.add(sideSky);
 const sideFrame=woodDark, sideFrameX=5.115;
 addBox(scene,'Camera-facing window near jamb',[.13,sideWindowHeight+.12,.18],[sideFrameX,sideWindowMidY,sideWindowNearZ],sideFrame);
 addBox(scene,'Camera-facing window far jamb',[.13,sideWindowHeight+.12,.18],[sideFrameX,sideWindowMidY,sideWindowFarZ],sideFrame);
 addBox(scene,'Camera-facing window top rail',[.13,.14,sideWindowWidth+.14],[sideFrameX,sideWindowTop,sideWindowCenterZ],sideFrame);
 addBox(scene,'Camera-facing window lower rail',[.13,.10,sideWindowWidth+.10],[sideFrameX,sideWindowBottom+.15,sideWindowCenterZ],sideFrame);
 addBox(scene,'Camera-facing deep carved sill',[.42,.16,sideWindowWidth+.24],[5.10,sideWindowBottom+.02,sideWindowCenterZ],woodLight);
 // Slim timber lattice shutters are hinged at both sides and folded outward, leaving the view clear.
 const sideShutterWidth=sideWindowWidth*.5-.08, sideShutterHeight=sideWindowHeight-.24;
 function makeSideOpenShutter(name,hingeZ,side){
  const pivot=new THREE.Group();pivot.name=name+' · outward hinge pivot';pivot.position.set(5.02,sideWindowBottom+.12,hingeZ);pivot.rotation.y=-Math.PI/2;scene.add(pivot);
  const localPivot=new THREE.Group();localPivot.position.set(0,0,0);pivot.add(localPivot);localPivot.rotation.y=side<0?1.05:-1.05;
  const cx=side<0?sideShutterWidth*.5:-sideShutterWidth*.5,z=0;
  addBox(localPivot,name+' outer stile',[.075,sideShutterHeight,.09],[cx+side*(sideShutterWidth*.5-.035),sideShutterHeight*.5,z],woodDark);
  addBox(localPivot,name+' hinge stile',[.085,sideShutterHeight,.10],[side*.035,sideShutterHeight*.5,z],woodDark);
  addBox(localPivot,name+' top rail',[sideShutterWidth,.075,.10],[cx,sideShutterHeight-.035,z],woodDark);
  addBox(localPivot,name+' bottom rail',[sideShutterWidth,.075,.10],[cx,.035,z],woodDark);
  for(let i=1;i<=4;i++){const x=side*(.12+i*(sideShutterWidth-.24)/5);addBox(localPivot,name+' vertical lattice bar',[.034,sideShutterHeight-.15,.045],[x,sideShutterHeight*.5,z+.015],woodLight,{castShadow:false});}
  for(let i=1;i<=4;i++){const y=i*sideShutterHeight/5;addBox(localPivot,name+' horizontal lattice bar',[sideShutterWidth-.12,.034,.045],[cx,y,z+.018],woodLight,{castShadow:false});}
  return pivot;
 }
 const sideLeftShutter=makeSideOpenShutter('Camera-facing left open lattice leaf',sideWindowNearZ+.04,-1);
 const sideRightShutter=makeSideOpenShutter('Camera-facing right open lattice leaf',sideWindowFarZ-.04,1);
 // Keep the camera-facing opening visually unobstructed: the two folded-out leaves
 // read as thin horizontal lines from this camera angle, so hide those two leaf groups.
 sideLeftShutter.visible=false;
 sideRightShutter.visible=false;

 // A poetic Chinese shanshui landscape is framed by the OPEN camera-facing window.
 // The view is composed like an ink-wash painting: distant layered peaks, soft mist,
 // a winding river, a few pine silhouettes and a tiny pavilion.  The geometry is
 // deliberately broad and understated so the window reads as a framed landscape.
 const sideFarMountainMat=new THREE.MeshBasicMaterial({color:'#a8b8b5',side:THREE.DoubleSide});
 const sideMidMountainMat=new THREE.MeshBasicMaterial({color:'#78918a',side:THREE.DoubleSide});
 const sideNearMountainMat=new THREE.MeshBasicMaterial({color:'#526f68',side:THREE.DoubleSide});
 const sideFrontMountainMat=new THREE.MeshBasicMaterial({color:'#354f4c',side:THREE.DoubleSide});
 const sideRiverMat=new THREE.MeshBasicMaterial({color:'#7199a0',side:THREE.DoubleSide});
 const sideRiverGlintMat=new THREE.MeshBasicMaterial({color:'#dce8e2',transparent:true,opacity:.12,depthWrite:false});
 const sideRiverGlints=[];
 const sideMoonReflectionMat=new THREE.MeshBasicMaterial({color:'#b9c9db',transparent:true,opacity:0,depthWrite:false});
 const sideMoonReflections=[];
 const sidePineMat=new THREE.MeshBasicMaterial({color:'#344c43',side:THREE.DoubleSide});
 const sidePineLightMat=new THREE.MeshBasicMaterial({color:'#526b5a',side:THREE.DoubleSide});
 const sideRockMat=new THREE.MeshBasicMaterial({color:'#667c76',side:THREE.DoubleSide});
 const sideMistMat=new THREE.MeshBasicMaterial({color:'#e0e7df',transparent:true,opacity:.30,depthWrite:false,side:THREE.DoubleSide});
 const sideCloudMat=new THREE.MeshBasicMaterial({color:'#e6e9df',transparent:true,opacity:.18,depthWrite:false,side:THREE.DoubleSide});
 const sidePavilionMat=new THREE.MeshBasicMaterial({color:'#52665e',side:THREE.DoubleSide});
 const sideLandscapeMaterials={farMountain:sideFarMountainMat,midMountain:sideMidMountainMat,nearMountain:sideNearMountainMat,frontMountain:sideFrontMountainMat,river:sideRiverMat,pine:sidePineMat,pineLight:sidePineLightMat,rock:sideRockMat,mist:sideMistMat,cloud:sideCloudMat,pavilion:sidePavilionMat};
 const sideLandscapeDayColors={
  farMountain:new THREE.Color('#b9c9c4'),midMountain:new THREE.Color('#8da69c'),nearMountain:new THREE.Color('#69877b'),frontMountain:new THREE.Color('#456357'),
  river:new THREE.Color('#83aeb1'),pine:new THREE.Color('#29483d'),pineLight:new THREE.Color('#54725c'),rock:new THREE.Color('#82968b'),
  mist:new THREE.Color('#e2e9df'),cloud:new THREE.Color('#eef0e6'),pavilion:new THREE.Color('#536e61')
 };
 const sideLandscapeNightColors={
  farMountain:new THREE.Color('#111923'),midMountain:new THREE.Color('#101820'),nearMountain:new THREE.Color('#0c1416'),frontMountain:new THREE.Color('#080e10'),
  river:new THREE.Color('#0b1720'),pine:new THREE.Color('#080f0e'),pineLight:new THREE.Color('#0c1512'),rock:new THREE.Color('#11191a'),
  mist:new THREE.Color('#151e24'),cloud:new THREE.Color('#111820'),pavilion:new THREE.Color('#101819')
 };
 function makeSideSilhouette(name,profile,x,baseY,material){
  const pts=new THREE.SplineCurve(profile.map(p=>new THREE.Vector2(p[0],p[1]))).getPoints(100);
  const shape=new THREE.Shape();shape.moveTo(pts[0].x,0);shape.lineTo(pts[0].x,pts[0].y);
  for(let k=1;k<pts.length;k++)shape.lineTo(pts[k].x,pts[k].y);
  shape.lineTo(pts[pts.length-1].x,0);shape.closePath();
  const mesh=new THREE.Mesh(new THREE.ShapeGeometry(shape,64),material);mesh.name=name;mesh.position.set(x,baseY,sideWindowCenterZ);mesh.rotation.y=-Math.PI/2;scene.add(mesh);return mesh;
 }
 function makeSidePaintShape(name,commands,x,baseY,material){
  const shape=new THREE.Shape();
  for(const cmd of commands){
   if(cmd[0]==='M')shape.moveTo(cmd[1],cmd[2]);
   else if(cmd[0]==='L')shape.lineTo(cmd[1],cmd[2]);
   else if(cmd[0]==='Q')shape.quadraticCurveTo(cmd[1],cmd[2],cmd[3],cmd[4]);
   else if(cmd[0]==='C')shape.bezierCurveTo(cmd[1],cmd[2],cmd[3],cmd[4],cmd[5],cmd[6]);
   else if(cmd[0]==='Z')shape.closePath();
  }
  const mesh=new THREE.Mesh(new THREE.ShapeGeometry(shape,56),material);mesh.name=name;mesh.position.set(x,baseY,sideWindowCenterZ);mesh.rotation.y=-Math.PI/2;scene.add(mesh);return mesh;
 }
 // Compose the view with the traditional three-distance principle:
 // high pale peaks recede into the sky, overlapping middle ridges frame an open valley,
 // and a darker foreground bank guides the eye toward a winding river.
 makeSideSilhouette('Distant cloud-veiled mountain peaks · three main summits',[
  [-6,.03],[-5.48,.48],[-5.02,1.02],[-4.53,1.48],[-4.08,1.18],[-3.58,1.88],[-3.02,1.35],[-2.48,.88],[-1.86,1.27],[-1.18,1.92],[-.62,2.34],[-.08,1.76],[.52,1.48],[1.18,2.02],[1.82,1.58],[2.48,1.02],[3.12,1.56],[3.76,1.18],[4.48,.72],[5.28,.34],[6,.03]
 ],16.55,1.43,sideFarMountainMat);
 makeSideSilhouette('Middle ink mountains · overlapping valley shoulders',[
  [-6,.02],[-5.34,.38],[-4.62,.66],[-3.90,.43],[-3.26,.86],[-2.62,.54],[-1.98,.34],[-1.34,.72],[-.62,1.08],[.02,.78],[.72,.90],[1.34,.49],[1.98,.82],[2.66,.51],[3.34,.75],[4.08,.48],[4.88,.38],[5.56,.24],[6,.02]
 ],15.12,1.43,sideMidMountainMat);
 makeSideSilhouette('Near green ridge · broken silhouettes around the river',[
  [-6,.02],[-5.22,.27],[-4.48,.48],[-3.82,.28],[-3.18,.58],[-2.52,.38],[-1.84,.22],[-1.08,.41],[-.30,.30],[.46,.50],[1.22,.27],[1.98,.54],[2.76,.31],[3.52,.54],[4.22,.30],[5.20,.15],[6,.02]
 ],13.82,1.43,sideNearMountainMat);
 makeSideSilhouette('Dark foreground ridge · asymmetrical banks',[
  [-6,.01],[-5.28,.18],[-4.48,.32],[-3.72,.18],[-3.02,.37],[-2.26,.20],[-1.52,.11],[-.80,.25],[-.08,.14],[.82,.30],[1.62,.15],[2.52,.32],[3.34,.17],[4.20,.33],[5.10,.12],[6,.01]
 ],12.78,1.43,sideFrontMountainMat);
 // A narrow white cascade drops from a cleft in the middle range into the valley river.
 makeSidePaintShape('Silver waterfall descending from a mountain cleft',[
  ['M',-.78,1.38],['C',-.66,1.16,-.88,.98,-.70,.76],['C',-.58,.60,-.72,.48,-.52,.34],
  ['L',-.39,.39],['C',-.57,.57,-.43,.70,-.56,.86],['C',-.72,1.07,-.49,1.20,-.62,1.39],['Z']
 ],12.02,1.43,sideCloudMat);
 // The river forms a soft S-curve: narrow in the distant valley, broader as it approaches.
 makeSidePaintShape('Winding river painted through the mountain valley',[
  ['M',.62,1.18],['C',.16,1.04,.18,.86,.78,.74],['C',1.54,.61,2.02,.47,1.90,.28],['C',1.78,.10,.82,.00,-.48,.05],
  ['L',-.56,.24],['C',.42,.20,1.34,.31,1.48,.47],['C',1.58,.60,.83,.57,.25,.69],['C',-.30,.82,.04,1.02,.62,1.18],['Z']
 ],11.48,1.43,sideRiverMat);
 // Foreground rock shelves frame the lower corners without closing the open central valley.
 makeSidePaintShape('Left foreground ink-wash rock shelf',[
  ['M',-6,.02],['C',-5.72,.26,-5.34,.34,-5.02,.25],['C',-4.76,.18,-4.60,.11,-4.34,.02],['Z']
 ],9.15,1.43,sideRockMat);
 makeSidePaintShape('Right foreground ink-wash rock shelf',[
  ['M',4.28,.02],['C',4.54,.16,4.86,.22,5.12,.34],['C',5.48,.40,5.76,.20,6,.06],['Z']
 ],9.18,1.43,sideRockMat);
 // A few thin water strokes, deliberately sparse like brush marks on silk.
 for(let i=0;i<7;i++){
  const glint=new THREE.Mesh(new THREE.BoxGeometry(.012,.012,.26+(i%3)*.16),sideRiverGlintMat);
  glint.name='Quiet brushlike river reflection';glint.position.set(11.48,1.93+(i%3)*.075,sideWindowCenterZ-1.15+(i%4)*.66);scene.add(glint);sideRiverGlints.push(glint);
 }
 for(let i=0;i<5;i++){
  const reflection=new THREE.Mesh(new THREE.BoxGeometry(.012,.009,.09+(i%2)*.06),sideMoonReflectionMat);
  reflection.name='Very faint silver moon reflection on the river';reflection.position.set(11.46,2.03+(i%2)*.035,sideWindowCenterZ-.82+i*.22);scene.add(reflection);sideMoonReflections.push(reflection);
 }
 // Soft horizontal mist bands separate the mountain planes and give the view depth.
 makeSidePaintShape('First translucent band of mountain mist',[
  ['M',-6,.46],['C',-4.5,.66,-3.4,.40,-2.0,.54],['C',-.5,.68,.5,.44,2.0,.55],['C',3.5,.70,4.8,.45,6,.58],['L',6,.83],['C',4.5,.70,3.1,.91,1.7,.76],['C',.3,.62,-.7,.86,-2.0,.72],['C',-3.6,.57,-4.7,.88,-6,.70],['Z']
 ],13.45,1.43,sideMistMat);
 makeSidePaintShape('Second distant mountain mist ribbon',[
  ['M',-6,1.12],['C',-4.6,1.28,-3.2,1.08,-1.8,1.20],['C',-.3,1.34,1.2,1.10,2.6,1.22],['C',4.0,1.34,5.0,1.16,6,1.22],['L',6,1.34],['C',4.3,1.28,3.1,1.48,1.5,1.36],['C',-.1,1.25,-1.2,1.48,-2.7,1.34],['C',-4.0,1.22,-5.1,1.43,-6,1.30],['Z']
 ],15.6,1.43,sideCloudMat);
 // Two pine silhouettes at the far edges act like a traditional painted window frame.
 function addPaintedPine(name,zCenter,height,width){
  const base=1.43, x=7.95;
  const trunkShape=new THREE.Shape();trunkShape.moveTo(-.035,0);trunkShape.lineTo(.035,0);trunkShape.lineTo(.02,height*.92);trunkShape.lineTo(-.02,height*.92);trunkShape.closePath();
  const trunk=new THREE.Mesh(new THREE.ShapeGeometry(trunkShape),sidePineMat);trunk.name=name+' trunk';trunk.position.set(x,base,zCenter);trunk.rotation.y=-Math.PI/2;scene.add(trunk);
  for(let tier=0;tier<5;tier++){
   const y=height*(.24+tier*.15),w=width*(1-tier*.145),top=y+height*.26;
   const sh=new THREE.Shape();sh.moveTo(-w*.62,y);sh.quadraticCurveTo(-w*.20,y+height*.05,0,top);sh.quadraticCurveTo(w*.18,y+height*.06,w*.62,y);sh.quadraticCurveTo(w*.25,y+height*.035,0,y+height*.015);sh.quadraticCurveTo(-w*.28,y+height*.04,-w*.62,y);sh.closePath();
   const mat=(tier%2===0)?sidePineMat:sidePineLightMat;
   const branch=new THREE.Mesh(new THREE.ShapeGeometry(sh,18),mat);branch.name=name+' layered pine bough';branch.position.set(x,base+y,zCenter);branch.rotation.y=-Math.PI/2;scene.add(branch);
  }
 }
 // Keep the left side of the window clear; only a small distant pine remains on the right bank.
 addPaintedPine('Small pine on the distant right bank',sideWindowCenterZ+1.92,1.42,.38);
 // A tiny pavilion sits on a distant ridge, almost like a seal in the composition.
 const pavilionX=14.15,pavilionZ=sideWindowCenterZ+.62,pavilionY=2.67;
 const pavilionBody=new THREE.Mesh(new THREE.PlaneGeometry(.32,.18),sidePavilionMat);pavilionBody.name='Tiny distant pavilion on the mountain';pavilionBody.position.set(pavilionX,pavilionY,pavilionZ);pavilionBody.rotation.y=-Math.PI/2;scene.add(pavilionBody);
 makeSidePaintShape('Pavilion roof silhouette',[
  ['M',.30,.02],['L',.15,.18],['L',0,.24],['L',-.15,.18],['L',-.30,.02],['L',-.17,.06],['L',0,.13],['L',.17,.06],['Z']
 ],pavilionX,pavilionY+.05,sidePavilionMat);
 // The sun and moon sit in open sky above the peaks, sharing the cutscene's day/night clock.
 const sideSunGlow=new THREE.Mesh(new THREE.SphereGeometry(1,28,20),new THREE.MeshBasicMaterial({color:'#f4d9a0',transparent:true,opacity:0,depthWrite:false}));
 sideSunGlow.name='Soft warm sun halo in the shanshui window';sideSunGlow.scale.set(.10,.40,.40);sideSunGlow.position.set(10.2,3.72,sideWindowCenterZ+.88);sideSunGlow.renderOrder=5;scene.add(sideSunGlow);
 const sideSunDisc=new THREE.Mesh(new THREE.SphereGeometry(1,32,24),new THREE.MeshBasicMaterial({color:'#f7e8bf',transparent:true,opacity:0,depthWrite:false}));
 sideSunDisc.name='Muted daytime sun in the shanshui window';sideSunDisc.scale.set(.13,.22,.22);sideSunDisc.position.set(10.16,3.72,sideWindowCenterZ+.88);sideSunDisc.renderOrder=6;scene.add(sideSunDisc);
 const sideMoonGlow=new THREE.Mesh(new THREE.SphereGeometry(1,28,20),new THREE.MeshBasicMaterial({color:'#b9c8d3',transparent:true,opacity:0,depthWrite:false}));
 sideMoonGlow.name='Subtle moon halo in the ink-wash night landscape';sideMoonGlow.scale.set(.10,.36,.36);sideMoonGlow.position.set(10.2,3.78,sideWindowCenterZ-.92);sideMoonGlow.renderOrder=5;scene.add(sideMoonGlow);
 const sideMoonDisc=new THREE.Mesh(new THREE.SphereGeometry(1,32,24),new THREE.MeshBasicMaterial({color:'#dce4e5',transparent:true,opacity:0,depthWrite:false}));
 sideMoonDisc.name='Pale moon in the ink-wash night landscape';sideMoonDisc.scale.set(.13,.19,.19);sideMoonDisc.position.set(10.16,3.78,sideWindowCenterZ-.92);sideMoonDisc.renderOrder=6;scene.add(sideMoonDisc);
 const sideMoonLight=new THREE.DirectionalLight(0x9bb7d8,.16);sideMoonLight.name='Extremely faint exterior moonlight only';sideMoonLight.position.set(9.0,7.5,-1.4);sideMoonLight.target.position.set(14.0,1.45,-.5);sideMoonLight.castShadow=false;scene.add(sideMoonLight);scene.add(sideMoonLight.target);
 Object.assign(exterior,{sideSunGlow,sideSunDisc,sideMoonGlow,sideMoonDisc,sideMaterials:sideLandscapeMaterials,sideDayColors:sideLandscapeDayColors,sideNightColors:sideLandscapeNightColors,sideMoonLight,sideRiverGlints,sideRiverGlintMat,sideMoonReflections,sideMoonReflectionMat});
 // The wall beside the bed remains solid: its former large window is now closed with timber lattice leaves.
 // This keeps the headboard and bedside cabinet firmly against an uninterrupted wall surface.
 for(const leaf of [leftShutter,rightShutter])leaf.rotation.y=0;
 // Front wall is closed by a pair of traditional timber doors; no open camera-facing edge.
 addBox(scene,'Front wall left section',[4.40,4.8,.18],[-3.05,2.40,3.50],plaster,{castShadow:false});
 addBox(scene,'Front wall right section',[4.40,4.8,.18],[3.05,2.40,3.50],plaster,{castShadow:false});
 addBox(scene,'Front wall door lintel',[1.70,1.60,.18],[0,4.00,3.50],plaster,{castShadow:false});
 const entryDoorMat=woodDark,entryInsetMat=wood;
 for(const side of [-1,1]){
  const dx=side*.425;
  addBox(scene,'Traditional entry door leaf',[.84,2.66,.095],[dx,1.33,3.385],entryDoorMat);
  addBox(scene,'Entry door recessed panel',[.66,2.34,.025],[dx,1.34,3.325],entryInsetMat);
  addBox(scene,'Entry door centre stile',[.07,2.52,.05],[dx-side*.17,1.34,3.30],woodDark);
  addBox(scene,'Entry door outer stile',[.07,2.52,.05],[dx+side*.36,1.34,3.30],woodDark);
  for(const yy of [.18,.64,1.95,2.50])addBox(scene,'Entry door horizontal rail',[.78,.075,.06],[dx,yy,3.30],woodDark);
  for(let j=1;j<4;j++)addBox(scene,'Entry door upper lattice',[.035,.55,.035],[dx-.25+j*.125,2.22,3.285],brass);
  addSphere(scene,'Entry door brass pull',[.045,.045,.035],[dx-side*.13,1.32,3.24],brass,18);
 }
 addBox(scene,'Entry threshold',[1.82,.10,.32],[0,.05,3.37],woodDark);
 // A real ceiling closes the room volume; exposed beams and perimeter cornice keep the roof believable.
 const ceiling=addBox(scene,'Full plaster ceiling · sealed roof underside',[10.5,.14,7.0],[0,4.84,0],plaster,{castShadow:false,receiveShadow:false});
 for(const z of [-2.75,-1.38,0,1.38,2.75])addBox(scene,'Ceiling cross beam',[10.5,.14,.17],[0,4.68,z],woodDark,{castShadow:false});
 // A complete pitched roof shell sits above the sealed ceiling; the interior ceiling remains uninterrupted.
 const roofMat=mat('#494039',.92);
 const roofWest=addBox(scene,'Complete pitched roof · west slope',[5.90,.20,7.28],[-2.78,5.31,0],roofMat,{castShadow:false});roofWest.rotation.z=.115;
 const roofEast=addBox(scene,'Complete pitched roof · east slope',[5.90,.20,7.28],[2.78,5.31,0],roofMat,{castShadow:false});roofEast.rotation.z=-.115;
 addBox(scene,'Pitched roof ridge beam',[.22,.28,7.30],[0,5.58,0],woodDark,{castShadow:false});
 for(const z of [-3.1,-2.07,-1.03,0,1.03,2.07,3.1])addBox(scene,'Roof eave cross tie',[10.2,.12,.10],[0,4.99,z],woodDark,{castShadow:false});
 addBox(scene,'Right wall cornice',[.20,.16,6.92],[5.13,4.58,0],woodDark,{castShadow:false});
 addBox(scene,'Front wall cornice',[10.42,.16,.20],[0,4.58,3.38],woodDark,{castShadow:false});
 addBox(scene,'Right wall dado rail',[.12,.12,6.82],[5.12,.72,0],woodDark,{castShadow:false});
 addBox(scene,'Front wall dado rail',[10.40,.12,.12],[0,.72,3.37],woodDark,{castShadow:false});
 // A restrained beam-end trim ties the roof to the existing rear and left walls.
 addBox(scene,'Rear wall cornice',[10.42,.16,.20],[0,4.58,-3.38],woodDark,{castShadow:false});
 addBox(scene,'Left wall cornice',[.20,.16,6.92],[-5.13,4.58,0],woodDark,{castShadow:false});
 // A modest dark dado rail and wall trim.
 addBox(scene,'Back dado rail',[10.4,.12,.12],[0,.72,-3.37],woodDark);
  addBox(scene,'Left dado rail',[.12,.12,6.8],[-5.12,.72,0],woodDark);

  // Functional furnishings of a well-kept late-imperial official's sleeping room.
  // 1) A full-height two-door wardrobe sits against the left wall (about 1.9 m high).
  const wardrobe=new THREE.Group();wardrobe.name='Two-door hardwood wardrobe';wardrobe.position.set(-3.72,0,-1.42);scene.add(wardrobe);
  addBox(wardrobe,'Wardrobe main carcass',[1.04,1.78,.60],[0,.99,0],woodDark);
  addBox(wardrobe,'Wardrobe lower plinth',[1.12,.13,.68],[0,.16,0],wood);
  addBox(wardrobe,'Wardrobe crown',[1.16,.12,.70],[0,1.92,0],woodLight);
  addBox(wardrobe,'Wardrobe top cap',[1.20,.055,.73],[0,2.005,0],woodDark);
  for(const x of [-.255,.255]){
   addBox(wardrobe,'Wardrobe front door',[.49,1.54,.055],[x,1.02,.326],wood);
   addBox(wardrobe,'Wardrobe recessed door panel',[.385,1.30,.018],[x,1.02,.362],woodDark);
   addBox(wardrobe,'Wardrobe raised door panel',[.335,1.24,.018],[x,1.02,.375],woodLight);
   for(const y of [.34,1.70])addSphere(wardrobe,'Wardrobe brass hinge',[.022,.055,.025],[x+(x<0?-.205:.205),y,.36],brass,16);
   addSphere(wardrobe,'Wardrobe door pull',[.035,.035,.035],[x+(x<0?.13:-.13),1.02,.405],brass,20);
  }
  for(const x of [-.42,.42])for(const z of [-.23,.23])addBox(wardrobe,'Wardrobe short foot',[.10,.16,.10],[x,.08,z],woodDark);

  // 2) A simple clothes stand (garment rack) is placed between the wardrobe and writing area.
  const clothesStand=new THREE.Group();clothesStand.name='Freestanding clothes rack';clothesStand.position.set(-2.30,0,-1.18);scene.add(clothesStand);
  for(const x of [-.42,.42]){
   addBox(clothesStand,'Clothes rack upright',[.085,1.62,.085],[x,.81,0],woodDark);
   addBox(clothesStand,'Clothes rack foot',[.58,.09,.18],[x,.12,0],wood);
   addSphere(clothesStand,'Clothes rack finial',[.105,.12,.105],[x,1.66,0],woodLight,20);
  }
  addCylinder(clothesStand,'Clothes rack crossbar',.045,.045,.92,[0,1.56,0],[/* placeholder */]);
  // Correct the crossbar material after construction, with its axis running between the posts.
  const rackBar=clothesStand.children[clothesStand.children.length-1];rackBar.material=woodDark;rackBar.rotation.z=Math.PI/2;
  const hangingRobe=mat('#76534a',.95,0,{map:fabricMap,bumpMap:fabricRelief,bumpScale:.010,roughnessMap:fabricRelief});
  addBox(clothesStand,'Folded hanging robe',[.57,.78,.10],[0,1.08,.04],hangingRobe);
  const robeSleeveL=addBox(clothesStand,'Hanging robe left sleeve',[.20,.48,.09],[-.34,1.22,.035],hangingRobe);robeSleeveL.rotation.z=-.28;
  const robeSleeveR=addBox(clothesStand,'Hanging robe right sleeve',[.20,.48,.09],[.34,1.22,.035],hangingRobe);robeSleeveR.rotation.z=.28;

  // 3) A writing desk is positioned in the brighter left-side area, with a low stool in front.
  const desk=new THREE.Group();desk.name='Hardwood writing desk';desk.position.set(-3.42,0,.48);scene.add(desk);
  addBox(desk,'Writing desk top',[1.58,.12,.76],[0,.78,0],woodDark);
  addBox(desk,'Writing desk top edge',[1.64,.045,.82],[0,.855,0],woodLight);
  for(const x of [-.66,.66])for(const z of [-.27,.27]){
   addBox(desk,'Writing desk leg',[.095,.72,.095],[x,.38,z],woodDark);
   addBox(desk,'Writing desk apron',[.12,.16,.62],[x,.68,0],wood);
  }
  addBox(desk,'Desk drawer front',[.62,.16,.045],[0,.66,.405],wood);
  addBox(desk,'Desk drawer inset',[.52,.095,.018],[0,.66,.433],woodDark);
  addSphere(desk,'Desk drawer pull',[.035,.035,.025],[0,.66,.455],brass,20);
  const bookA=addBox(desk,'Thread-bound book',[.28,.065,.22],[-.48,.91,-.16],mat('#75443b',.9));bookA.rotation.y=-.08;
  const bookB=addBox(desk,'Second thread-bound book',[.25,.055,.20],[-.45,.97,-.15],mat('#4b5548',.92));bookB.rotation.y=.10;
  addCylinder(desk,'Brush holder',.095,.11,.19,[.48,.96,-.12],mat('#9d7f5b',.42));
  for(let i=0;i<4;i++){
   const brush=addCylinder(desk,'Calligraphy brush',.012,.018,.36,[.43+i*.035,1.205,-.12],woodDark, [0,0,(i-1.5)*.08],12);
   addSphere(desk,'Brush tip',[.018,.035,.018],[.43+i*.035,1.02,-.12],mat('#292521',.95),12);
  }
  addBox(desk,'Rolled calligraphy paper',[.45,.035,.12],[.06,.93,.13],pillowMat);
  const stool=new THREE.Group();stool.name='Writing stool';stool.position.set(-3.16,0,1.24);scene.add(stool);
  addBox(stool,'Stool seat',[.48,.12,.43],[0,.43,0],woodLight);
  for(const x of [-.17,.17])for(const z of [-.14,.14])addBox(stool,'Stool leg',[.065,.40,.065],[x,.20,z],woodDark);
  addBox(stool,'Stool stretcher front',[.37,.055,.055],[0,.20,.16],wood);

  // 4) A three-panel folding screen separates the sleeping area from the working side of the room.
  const screen=new THREE.Group();screen.name='Three-panel folding screen · moved to the left alcove clear of the bed and walking route';screen.position.set(-2.20,0,-.55);screen.rotation.y=Math.PI/2;screen.scale.set(.85,1,1);scene.add(screen);
  const screenCloth=mat('#9b8166',.96,0,{map:fabricMap,bumpMap:fabricRelief,bumpScale:.008,roughnessMap:fabricRelief,side:THREE.DoubleSide});
  for(let i=0;i<3;i++){
   const px=i*.62;
   const panel=addBox(screen,'Folding screen wooden frame',[.60,1.78,.075],[px,.91,0],woodDark);
   addBox(screen,'Folding screen inset textile',[.48,1.60,.026],[px,.91,.052],screenCloth,{castShadow:false});
   for(const dx of [-.255,.255])addBox(screen,'Screen vertical moulding',[.035,1.69,.045],[px+dx,.91,.075],woodLight);
   for(const yy of [.12,1.70])addBox(screen,'Screen horizontal moulding',[.55,.045,.045],[px,yy,.075],woodLight);
   // Alternating shallow folds make the three leaves read as a hinged screen.
  }
  for(let i=0;i<4;i++)addSphere(screen,'Folding screen brass hinge',[.028,.055,.025],[i*.62-.31,.94,.105],brass,16);

  // 5) A low storage chest rests near the foot of the bed, not in the walking path.
  const chest=new THREE.Group();chest.name='Low storage chest';chest.position.set(1.55,0,.78);scene.add(chest);
  addBox(chest,'Storage chest body',[1.06,.43,.58],[0,.28,0],woodDark);
  addBox(chest,'Storage chest lid',[1.12,.095,.64],[0,.54,0],wood);
  addBox(chest,'Storage chest front panel',[.78,.25,.035],[0,.29,.31],wood);
  addBox(chest,'Storage chest panel inset',[.68,.16,.018],[0,.29,.334],woodDark);
  addBox(chest,'Chest brass lock plate',[.10,.13,.025],[0,.31,.36],brass);
  addSphere(chest,'Chest lock pin',[.025,.025,.025],[0,.31,.38],woodDark,16);
  for(const x of [-.42,.42])for(const z of [-.22,.22])addBox(chest,'Chest foot',[.09,.12,.09],[x,.06,z],woodDark);

  // 6) A compact washbasin stand and bronze basin sit by the wall, away from the bed.
  const washstand=new THREE.Group();washstand.name='Washbasin stand';washstand.position.set(-3.72,0,2.15);scene.add(washstand);
  addBox(washstand,'Washstand lower ring',[.62,.07,.52],[0,.20,0],woodDark);
  addBox(washstand,'Washstand upper ring',[.68,.08,.58],[0,.59,0],wood);
  for(const x of [-.25,.25])for(const z of [-.20,.20])addBox(washstand,'Washstand leg',[.07,.58,.07],[x,.29,z],woodDark);
  const basinMat=new THREE.MeshPhysicalMaterial({color:'#8b765c',roughness:.42,metalness:.46,clearcoat:.12,clearcoatRoughness:.3});
  addCylinder(washstand,'Bronze wash basin',.25,.19,.12,[0,.70,0],basinMat,[0,0,0],40);
  const basinRim=new THREE.Mesh(new THREE.TorusGeometry(.235,.018,12,48),brass);basinRim.position.set(0,.765,0);basinRim.rotation.x=Math.PI/2;washstand.add(basinRim);
  addCylinder(washstand,'Water surface',.205,.205,.008,[0,.762,0],mat('#778d8b',.2,.12),[0,0,0],40);

  // 7) A restrained landscape hanging completes the wall without crowding the composition.
  const scrollCanvas=document.createElement('canvas');scrollCanvas.width=256;scrollCanvas.height=512;
  const scrollCtx=scrollCanvas.getContext('2d');scrollCtx.fillStyle='#d6c5a4';scrollCtx.fillRect(0,0,256,512);
  scrollCtx.strokeStyle='rgba(92,67,43,.35)';scrollCtx.lineWidth=5;scrollCtx.strokeRect(12,12,232,488);
  scrollCtx.fillStyle='#40372f';scrollCtx.font='bold 40px sans-serif';scrollCtx.textAlign='center';scrollCtx.fillText('STILLNESS',128,190);
  scrollCtx.font='17px sans-serif';scrollCtx.fillText('SILENT NIGHT',128,245);
  const scrollTexture=new THREE.CanvasTexture(scrollCanvas);scrollTexture.colorSpace=THREE.SRGBColorSpace;scrollTexture.anisotropy=8;
  const scrollMat=new THREE.MeshStandardMaterial({map:scrollTexture,roughness:.92,side:THREE.DoubleSide});
  const hangingScroll=new THREE.Mesh(new THREE.PlaneGeometry(.62,1.24),scrollMat);hangingScroll.name='Calligraphy hanging scroll · relocated beside the large window';hangingScroll.position.set(-3.42,3.08,-3.385);scene.add(hangingScroll);
  addCylinder(scene,'Scroll upper hanging rod',.035,.035,.72,[-3.42,3.72,-3.35],woodDark,[0,0,Math.PI/2],20);
  addCylinder(scene,'Scroll lower hanging rod',.035,.035,.72,[-3.42,2.44,-3.35],woodDark,[0,0,Math.PI/2],20);

  // Real-scale canopy bed turned 90 degrees in plan; headboard remains adjacent to the bedside cabinet.
  // The long 2.03 m axis now runs along the room depth instead of across the frame.
  const bed=new THREE.Group();bed.name='Large traditional canopy bed · visible grounded corner supports · headboard flush to rear wall';bed.position.set(3.85,0,-2.20);bed.scale.set(1.00,.88,1.00);bed.rotation.y=-Math.PI/2;scene.add(bed);
 // The apron is deliberately narrower than the mattress so the four support legs remain visible.
 addBox(bed,'Bed deck support panel · flush between rail and mattress',[2.06,.12,1.43],[0,.58,0],woodDark);
 addBox(bed,'Mattress · clear of canopy support posts',[2.06,.28,1.40],[0,.78,0],pillowMat);
 // A perimeter frame with a centre bearer replaces the old solid slab, so the corner posts meet the rails instead of passing through them.
 addBox(bed,'Bed base rail · left longitudinal side',[2.07,.20,.10],[0,.42,-.765],wood);
 addBox(bed,'Bed base rail · right longitudinal side',[2.07,.20,.10],[0,.42,.765],wood);
 addBox(bed,'Bed base rail · head cross beam',[.10,.20,1.43],[-1.085,.42,0],wood);
 addBox(bed,'Bed base rail · foot cross beam',[.10,.20,1.43],[1.085,.42,0],wood);
 addBox(bed,'Bed central support rail',[2.07,.20,.08],[0,.42,0],wood);
 for(const x of [-1.13,1.13])for(const z of [-.81,.81]){
  // Each leg and its wider foot shoe has a true y=0 lower face, flush with the floor top.
  addBox(bed,'Bed corner support leg',[.19,.63,.19],[x,.385,z],woodDark);
  addBox(bed,'Bed floor-contact foot shoe',[.23,.07,.23],[x,.035,z],woodDark);
  addCylinder(bed,'Canopy post cap · seated on the support leg',.11,.08,.08,[x,.74,z],brass);
  addCylinder(bed,'Canopy post · seated on the cap',.055,.07,1.95,[x,1.755,z],woodDark);
  addSphere(bed,'Post finial · resting on the canopy rail',[.10,.15,.10],[x,2.98,z],woodLight,20);
 }
 addBox(bed,'Carved headboard · seated on the bed deck',[.18,1.38,1.42],[-1.12,1.33,0],woodDark);
 addBox(bed,'Headboard inset',[.045,.92,1.20],[-1.0075,1.40,0],woodLight);
 for(let i=0;i<5;i++)addBox(bed,'Headboard fret',[.035,.72,.045],[-.9675,1.38,-.48+i*.24],brass);
 // Canopy rails and a simple decorative crest.
 addBox(bed,'Canopy long rail',[2.37,.10,.10],[0,2.78,-.81],woodDark);
 addBox(bed,'Canopy near rail',[2.37,.10,.10],[0,2.78,.81],woodDark);
 addBox(bed,'Canopy cross rail',[.10,.10,1.73],[1.13,2.78,0],woodDark);
 addBox(bed,'Canopy rear cross rail',[.10,.10,1.73],[-1.13,2.78,0],woodDark);
 // Pillow and folded blanket.
 addBox(bed,'Pillow · resting against the headboard',[.46,.19,.74],[-.80,1.015,-.02],pillowMat);
 // No quilt or secondary mattress is spawned during the sleep animation; the original bed mattress remains visible throughout.
 // Both pieces are aligned to the same rear wall: the bed headboard and cabinet back sit flush to the interior wall face.
 const table=new THREE.Group();table.name='Bedside cabinet · visibly grounded on four feet · flush against rear wall beside the bed headboard';table.position.set(2.55,0,-3.01);scene.add(table);
 // The inset plinth touches the floor, while four feet protrude beyond the cabinet body and remain visible.
 // A continuous recessed plinth touches the floor; no separate cabinet feet are exposed.
 addBox(table,'Cabinet floor-contact inset plinth',[.60,.13,.48],[0,.065,0],woodDark);
 addBox(table,'Cabinet body',[.68,.38,.56],[0,.32,0],woodDark);
 addBox(table,'Cabinet upper moulding',[.84,.055,.70],[0,.5375,0],woodLight);
 addBox(table,'Cabinet tabletop',[.90,.07,.76],[0,.60,0],woodDark);
 addBox(table,'Drawer front · flush to cabinet face',[.52,.15,.045],[0,.31,.3025],wood);
 addBox(table,'Drawer inset · seated on drawer front',[.44,.09,.02],[0,.31,.335],woodDark);
 const knob=addSphere(table,'Brass drawer knob',[.028,.028,.022],[0,.31,.359],brass,20);
 // The cabinet is supported by its continuous floor-contact plinth, with no visible legs or shoes.
 addBox(table,'Table top rim',[.94,.025,.80],[0,.6475,0],brass);
 const incenseRest=addCylinder(table,'Glazed ceramic incense rest · compact diameter',.165,.175,.04,[0,.68,0],physical('#b8b0a0',.42,{clearcoat:.18}),[0,0,0],48);
 // Rebuild the current Level-1 duck snapshot with the bedroom's own Three.js r160 classes.
 // If export/parsing fails for any reason, keep the entire bedroom scene alive with its safe model.
 let levelOneDuck=null;
 try{
  const duckSnapshot=typeof window.__serializeSuisuiDuckForBedroom==='function'?window.__serializeSuisuiDuckForBedroom():null;
  if(duckSnapshot)levelOneDuck=new THREE.ObjectLoader().parse(duckSnapshot);
 }catch(error){console.warn('Level-1 duck conversion failed; bedroom animation will use its safe fallback model.',error);levelOneDuck=null;}
 let duck;
 if(levelOneDuck){
  duck=new THREE.Group();duck.name='Suisui Duck · converted from the exact Level-1 model';duck.add(levelOneDuck);
  levelOneDuck.position.set(0,0,0);levelOneDuck.rotation.set(0,0,0);
  levelOneDuck.updateMatrixWorld(true);
  const duckBounds=new THREE.Box3().setFromObject(levelOneDuck),duckSize=duckBounds.getSize(new THREE.Vector3()),duckCenter=duckBounds.getCenter(new THREE.Vector3());
  const duckMax=Math.max(duckSize.x,duckSize.y,duckSize.z)||1,duckDisplaySize=.56,duckScale=duckDisplaySize/duckMax;
  levelOneDuck.position.set(-duckCenter.x,-duckCenter.y,-duckCenter.z);
  duck.scale.setScalar(duckScale);
  const duckFootY=.70;
  duck.position.set(0,duckFootY+duckSize.y*duckScale*.5,0);
  // The duck's beak sits toward the front (+Z after the bedside 180° turn).
  // Store this anchor in the duck group's unscaled local coordinates; multiplying
  // by duckScale here would apply scale twice and place smoke inside the head.
  duck.userData.smokeMouth={x:0,y:duckSize.y*.34,z:-duckSize.z*.31};
  duck.traverse(node=>{if(node.isMesh){node.castShadow=true;node.receiveShadow=true;}});
 }else{
  duck=makeSuisuiDuck();duck.scale.setScalar(.42);duck.rotation.y=-Math.PI/2;duck.position.set(0,.673,0);
  // Exact local position of the beak on the built-in fallback duck.
  duck.userData.smokeMouth={x:.18,y:1.025,z:.04};
 }
 // Turn the bedside duck around by exactly 180 degrees and soften its ceramic colour palette.
 duck.rotation.y+=Math.PI;
 softenSuisuiDuckMaterials(duck);
 table.add(duck);duck.updateMatrixWorld(true);
 // Place the freestanding candle stand on the left side of the bedside cabinet,
 // close to the cabinet but clear of its footprint and the rear wall.
 const candleStand=new THREE.Group();candleStand.name='Candle stand · left of the bedside cabinet';
 candleStand.position.set(1.83,0,-3.10);scene.add(candleStand);
 addBox(candleStand,'Candle stand floor plinth',[.32,.06,.32],[0,.03,0],woodDark);
 for(const x of [-.12,.12])for(const z of [-.12,.12])addBox(candleStand,'Candle stand leg',[.05,.50,.05],[x,.31,z],woodDark);
 addBox(candleStand,'Candle stand tabletop',[.38,.06,.38],[0,.59,0],woodLight);
 addCylinder(candleStand,'Bronze candle holder',.055,.07,.055,[0,.6475,0],brass);
 addCylinder(candleStand,'Ivory candle',.025,.027,.16,[0,.755,0],physical('#e6d7b9',.55));
 // A visible, softly layered teardrop flame sits directly on the candle wick.
 // The warm outer shell, yellow inner flame and pale core create a natural candle colour gradient.
 const flame=new THREE.Group();flame.name='Visible natural candle flame';candleStand.add(flame);flame.position.set(0,.835,0);
 const flameOuterMat=new THREE.MeshBasicMaterial({color:'#f0782e',transparent:true,opacity:.94,depthWrite:false,toneMapped:false,side:THREE.DoubleSide});
 const flameInnerMat=new THREE.MeshBasicMaterial({color:'#ffbd58',transparent:true,opacity:.92,depthWrite:false,toneMapped:false,side:THREE.DoubleSide});
 const flameCoreMat=new THREE.MeshBasicMaterial({color:'#fff0c2',transparent:true,opacity:.86,depthWrite:false,toneMapped:false,side:THREE.DoubleSide});
 const flameGlowMat=new THREE.MeshBasicMaterial({color:'#ffb65f',transparent:true,opacity:.10,depthWrite:false,toneMapped:false});
 const outerProfile=[[0,0],[.010,.012],[.020,.040],[.023,.062],[.018,.092],[.011,.125],[.005,.153],[0,.171]].map(p=>new THREE.Vector2(p[0],p[1]));
 const innerProfile=[[0,0],[.007,.010],[.013,.030],[.014,.048],[.010,.071],[.005,.096],[0,.121]].map(p=>new THREE.Vector2(p[0],p[1]));
 const coreProfile=[[0,0],[.004,.009],[.007,.024],[.006,.041],[.003,.058],[0,.072]].map(p=>new THREE.Vector2(p[0],p[1]));
 const flameOuter=new THREE.Mesh(new THREE.LatheGeometry(outerProfile,20),flameOuterMat);flameOuter.name='Candle flame outer orange shell';flameOuter.position.y=0;flame.add(flameOuter);
 const flameInner=new THREE.Mesh(new THREE.LatheGeometry(innerProfile,20),flameInnerMat);flameInner.name='Candle flame golden inner body';flameInner.position.set(0,.003,.001);flame.add(flameInner);
 const flameCore=new THREE.Mesh(new THREE.LatheGeometry(coreProfile,16),flameCoreMat);flameCore.name='Candle flame pale central core';flameCore.position.set(-.002,.004,.002);flame.add(flameCore);
 const flameGlow=new THREE.Mesh(new THREE.SphereGeometry(1,20,14),flameGlowMat);flameGlow.name='Very subtle candle flame halo';flameGlow.scale.set(.050,.105,.050);flameGlow.position.set(0,.075,0);flame.add(flameGlow);
 flame.userData.outer=flameOuter;flame.userData.inner=flameInner;flame.userData.core=flameCore;flame.userData.glow=flameGlow;
 flame.userData.materials=[flameOuterMat,flameInnerMat,flameCoreMat,flameGlowMat];
 flame.userData.baseOpacities=[.94,.92,.86,.10];
 addCylinder(candleStand,'Short dark candle wick',.0035,.0035,.022,[0,.846,0],mat('#49362a',.96),[0,0,0],10);
 // The candle is the only night-time interior light source; disable hard point-light shadows
 // so its warm illumination falls gently across nearby objects instead of creating sharp edges.
 const candleLight=new THREE.PointLight(0xffc58a,0,2.85,2.0);candleLight.position.set(1.83,.98,-3.10);scene.add(candleLight);
 candleLight.castShadow=false;
 const sun=new THREE.DirectionalLight(0xffd9a4,0);sun.position.set(2.5,5,3.5);sun.castShadow=true;sun.shadow.mapSize.set(2048,2048);sun.shadow.camera.left=-6;sun.shadow.camera.right=6;sun.shadow.camera.top=5.2;sun.shadow.camera.bottom=-5.2;sun.shadow.camera.near=.2;sun.shadow.camera.far=18;sun.shadow.bias=-.00010;sun.shadow.normalBias=.018;sun.shadow.radius=4.5;scene.add(sun);scene.add(sun.target);sun.target.position.set(0,1,0);
 const hemi=new THREE.HemisphereLight(0x33496d,0x30261f,0);scene.add(hemi);
 const windowFill=new THREE.DirectionalLight(0x8aa8d8,0);windowFill.position.set(1.5,3,-2.0);scene.add(windowFill);
  // Use the Level-3 blue official's matching model geometry, built locally with
  // this cutscene's Three.js r160 module so no private cross-script helper is called.
  const officialModel=createLevel3BlueOfficialForLevel2(fabricRelief);
  const person=officialModel.person;
  const torso=officialModel.torso;
  person.position.set(.05,.02,2.25);person.visible=false;
  scene.add(person);
  // The wushamao is part of the official model; no sleeping cap is substituted.
  const officialHat=null,sleepCap=null;
 const walkRoute=new THREE.CatmullRomCurve3([
  new THREE.Vector3(.05,.02,2.25),new THREE.Vector3(1.25,.02,2.25),
  new THREE.Vector3(2.72,.02,2.25),new THREE.Vector3(2.72,.02,-1.40)
 ],false,'centripetal',.5);
 // Small bedside screen / incense smoke keep the model luminous but not overexposed.
 const smoke=makeSmokeSystem(scene,duck);
 return {scene,skyMat,sideSkyMat,sun,candleLight,flame,person,torso,officialHat,sleepCap,smoke,duck,bed,table,screen,walkRoute,windowFill,hemi,exterior};
}

function createCutscene(){
 const renderer=new THREE.WebGLRenderer({canvas:bedCanvas,antialias:true,alpha:false,powerPreference:'high-performance'});
 renderer.setPixelRatio(Math.min(window.devicePixelRatio||1,window.suisuiMobile?1:1.65));renderer.setSize(innerWidth,innerHeight,false);
 renderer.outputColorSpace=THREE.SRGBColorSpace;renderer.toneMapping=THREE.ACESFilmicToneMapping;renderer.toneMappingExposure=1.04;
 renderer.shadowMap.enabled=true;renderer.shadowMap.type=THREE.PCFSoftShadowMap;renderer.shadowMap.autoUpdate=true;
 const room=makeRoom();const scene=room.scene;
 const cameraAspect=innerWidth/Math.max(1,innerHeight);
 const initialFov=cameraAspect<1.40?32.5:cameraAspect>2.05?27:28.5;
 const camera=new THREE.PerspectiveCamera(initialFov,cameraAspect,.1,60);
 // Low, near-eye-level frontal view: reduce the downward pitch further without
 // changing the established framing, zoom, or the duck's screen position.
 const cameraPosition=new THREE.Vector3(-.85,1.30,-1.93);
 const baseCameraTarget=new THREE.Vector3(1.15,1.12,-2.03);
 const goldenScreenX=.382;const goldenNdcX=goldenScreenX*2-1;
 const focusWorld=room.duck.getWorldPosition(new THREE.Vector3());focusWorld.y+=.29;
 function frameDuckOnGoldenLine(){
  camera.position.copy(cameraPosition);const target=baseCameraTarget.clone();
  for(let i=0;i<4;i++){
   camera.lookAt(target);camera.updateMatrixWorld(true);
   const projected=focusWorld.clone().project(camera);
   const view=focusWorld.clone().applyMatrix4(camera.matrixWorldInverse);
   const depth=Math.max(.1,-view.z);
   const right=new THREE.Vector3().setFromMatrixColumn(camera.matrixWorld,0);
   const correction=(projected.x-goldenNdcX)*depth*Math.tan(THREE.MathUtils.degToRad(camera.fov*.5))*camera.aspect;
   target.addScaledVector(right,correction);
  }
  camera.lookAt(target);camera.updateMatrixWorld(true);
 }
 frameDuckOnGoldenLine();
 let composer=null,bokeh=null;
 try{
  if(window.suisuiMobile)throw new Error('Mobile direct-render mode');composer=new EffectComposer(renderer);composer.addPass(new RenderPass(scene,camera));
  bokeh=new BokehPass(scene,camera,{focus:4.0,aperture:.0080,maxblur:.018});composer.addPass(bokeh);composer.addPass(new OutputPass());
 }catch(postError){
  console.warn('Bedroom post-processing is unavailable; using the direct WebGL render path instead.',postError);
  try{composer?.dispose?.();}catch(_cleanupError){}
  composer={passes:[],render:()=>renderer.render(scene,camera),setSize:()=>{},dispose:()=>{}};bokeh=null;
 }
 scene.traverse(o=>{if(o.isMesh){o.castShadow=true;o.receiveShadow=true;if(o.material&&'envMapIntensity' in o.material)o.material.envMapIntensity=.9}});
 // Large architectural surfaces should receive light but not become giant shadow casters.
 for(const name of ['Back wall left','Back wall right','Wall below window','Wall above window','Left side wall','Right wall rear pier','Right wall front pier','Right wall below side window','Right wall above side window','Front wall left section','Front wall right section','Front wall door lintel','Right wall cornice','Front wall cornice','Right wall dado rail','Front wall dado rail','Rear wall cornice','Left wall cornice']){
  const architecturalMesh=scene.getObjectByName(name);if(architecturalMesh){architecturalMesh.castShadow=false;architecturalMesh.receiveShadow=true;}
 }
 const ceilingMesh=scene.getObjectByName('Full plaster ceiling · sealed roof underside');if(ceilingMesh){ceilingMesh.castShadow=false;ceilingMesh.receiveShadow=false;}
 const focusView=focusWorld.clone().applyMatrix4(camera.matrixWorldInverse);if(bokeh&&bokeh.uniforms&&bokeh.uniforms.focus)bokeh.uniforms.focus.value=Math.max(.1,-focusView.z);
 function resize(){const w=Math.max(1,innerWidth),h=Math.max(1,innerHeight);camera.aspect=w/h;if(camera.aspect<1.40)camera.fov=32.5;else if(camera.aspect>2.05)camera.fov=27;else camera.fov=28.5;camera.updateProjectionMatrix();frameDuckOnGoldenLine();renderer.setPixelRatio(Math.min(window.devicePixelRatio||1,window.suisuiMobile?1:1.65));renderer.setSize(w,h,false);composer.setSize(w,h);if(bokeh&&bokeh.uniforms){bokeh.uniforms.aspect.value=camera.aspect;const resizedFocus=focusWorld.clone().applyMatrix4(camera.matrixWorldInverse);bokeh.uniforms.focus.value=Math.max(.1,-resizedFocus.z);}}
 window.addEventListener('resize',resize);bedResize=()=>window.removeEventListener('resize',resize);
 return {renderer,composer,scene,camera,room,bokeh,focus:Math.max(.1,-focusView.z),resize};
}

function animateCutscene(state,elapsed,dt){
 const {room,bokeh}=state;const t=elapsed;
 // Night-to-day lighting, smoke and character motion share the same cutscene clock.
 const day=smooth(12.4,19.0,t);room.skyMat.uniforms.uDay.value=day;if(room.sideSkyMat&&room.sideSkyMat.uniforms.uDay)room.sideSkyMat.uniforms.uDay.value=day;
 // Exterior objects move from cool moonlit tones to clear daylight together with the room.
 const ext=room.exterior;if(ext){
  ext.sunDisc.material.opacity=day;ext.sunGlow.material.opacity=day*.24;ext.moonDisc.material.opacity=1-day;
  ext.sunDisc.visible=day>.015;ext.sunGlow.visible=day>.015;ext.moonDisc.visible=day<.985;
  for(const key of Object.keys(ext.materials))ext.materials[key].color.copy(ext.nightColors[key]).lerp(ext.dayColors[key],day);
  if(ext.sideMaterials){
   for(const key of Object.keys(ext.sideMaterials))ext.sideMaterials[key].color.copy(ext.sideNightColors[key]).lerp(ext.sideDayColors[key],day);
   ext.sideSunDisc.material.opacity=day;ext.sideSunGlow.material.opacity=day*.34;
   ext.sideMoonDisc.material.opacity=(1-day)*.94;ext.sideMoonGlow.material.opacity=(1-day)*.11;
    // Keep only a very faint exterior moon sheen on the landscape; it does not illuminate the room.
    ext.sideMoonLight.intensity=(1-day)*.025;ext.sideRiverGlintMat.opacity=mix(.055,.19,day);ext.sideMoonReflectionMat.opacity=(1-day)*.12;
    ext.sideSunDisc.visible=day>.01;ext.sideSunGlow.visible=day>.01;ext.sideMoonDisc.visible=day<.99;ext.sideMoonGlow.visible=day<.99;
   ext.sideSunDisc.position.y=3.38+.34*day;ext.sideSunGlow.position.y=3.38+.34*day;
   ext.sideMoonDisc.position.y=3.82-.32*day;ext.sideMoonGlow.position.y=3.82-.32*day;
  }
 }
 room.sun.intensity=mix(0,2.75,day);room.sun.color.setRGB(mix(.30,1.0,day),mix(.39,.91,day),mix(.66,.78,day));
 // Night interior lighting comes only from the bedside candle. Window fill and hemisphere light fade fully to zero.
 room.windowFill.intensity=mix(0,1.35,day);room.windowFill.color.setRGB(mix(.40,.91,day),mix(.50,.96,day),mix(.73,1.0,day));room.hemi.intensity=mix(0,.92,day);room.hemi.color.setRGB(mix(.18,.86,day),mix(.24,.91,day),mix(.39,.96,day));room.hemi.groundColor.setRGB(mix(.085,.58,day),mix(.070,.49,day),mix(.060,.40,day));
 // Gentle, irregular candle flicker. As daylight fills the room, the flame tapers,
 // its amber halo fades, and the wick goes dark; the candle itself remains in place.
 const candleFlicker=.035*Math.sin(t*8.7)+.022*Math.sin(t*13.9+1.4)+.012*Math.sin(t*23.1+.6);
 const flameStrength=1-smooth(.66,.86,day);
 room.candleLight.intensity=Math.max(0,(.86+candleFlicker)*flameStrength);
 room.candleLight.position.x=1.83+.010*Math.sin(t*7.3);
 room.candleLight.position.z=-3.10+.008*Math.sin(t*9.1+1.2);
 room.flame.visible=flameStrength>.004;
 room.flame.scale.y=.14+.86*flameStrength;
 room.flame.rotation.z=.045*Math.sin(t*8.1)+.018*Math.sin(t*13.7+.8);
 room.flame.rotation.x=.022*Math.sin(t*6.4+1.1);
 room.flame.userData.outer.scale.y=.97+.07*Math.sin(t*10.8);
 room.flame.userData.inner.scale.y=.96+.08*Math.sin(t*9.2+1.3);
 room.flame.userData.core.scale.y=.94+.10*Math.sin(t*11.6+.5);
 for(let i=0;i<room.flame.userData.materials.length;i++)room.flame.userData.materials[i].opacity=room.flame.userData.baseOpacities[i]*flameStrength;
 room.flame.userData.glow.material.opacity=(.075+.018*(.5+.5*Math.sin(t*7.4)))*flameStrength;
 room.scene.fog.color.setRGB(mix(.018,.55,day),mix(.027,.69,day),mix(.064,.82,day));room.scene.fog.near=mix(13,22,day);room.scene.fog.far=mix(27,42,day);if(room.scene.background&&room.scene.background.isColor)room.scene.background.setRGB(mix(.012,.42,day),mix(.024,.62,day),mix(.060,.82,day));
 const person=room.person,route=room.walkRoute;
  // Keep the Ming official's black gauze wushamao visible throughout the full cutscene.
  if(room.officialHat)room.officialHat.visible=true;if(room.sleepCap)room.sleepCap.visible=false;
 const routeWalk=smooth(2.0,6.6,t);
 const routePoint=route.getPointAt(routeWalk);const routeTangent=route.getTangentAt(Math.min(.9999,Math.max(.0001,routeWalk))).normalize();
 const routeYaw=Math.atan2(routeTangent.x,routeTangent.z);
 person.visible=t>=2.0&&t<=22.72;
 if(t<6.6){
  person.position.copy(routePoint);person.position.y+=Math.abs(Math.sin(t*8))*.024;
  person.rotation.set(0,routeYaw,0);
 }else if(t<7.8){
  // Pause at the bed edge and sit before getting onto the mattress.
  const sit=smooth(6.6,7.8,t);
  person.position.set(2.72,mix(.02,.42,sit),-1.40);
  person.rotation.set(0,Math.PI/2,mix(0,.12,sit));
 }else if(t<9.5){
  // Lie down from the near edge. The root rises as the body rotates, keeping
  // the torso's lowest surface at or above the mattress top (about 0.81 m).
  const lie=smooth(7.8,9.5,t);
  person.position.set(mix(2.72,3.85,lie),mix(.42,1.04,lie),-1.40);
  person.rotation.set(-Math.PI*.5*lie,mix(Math.PI/2,0,lie),mix(.12,0,lie));
 }else if(t<18.2){
  // Sleeping: mattress contact is established, head aligns with the pillow,
  // and the quilt covers the body while leaving the head visible.
  person.position.set(3.85,1.04,-1.40);person.rotation.set(-Math.PI/2,0,0);
 }else if(t<19.55){
  // Wake and sit up, moving toward the bed edge rather than through the mattress.
  const wake=smooth(18.2,19.55,t);
  person.position.set(mix(3.85,2.72,wake),mix(1.04,.42,wake),-1.40);
  person.rotation.set(-Math.PI*.5*(1-wake),mix(0,Math.PI/2,wake),mix(0,.12,wake));
 }else if(t<20.15){
  const stand=smooth(19.55,20.15,t);
  person.position.set(2.72,mix(.42,.02,stand),-1.40);
  person.rotation.set(0,Math.PI/2,0);
 }else{
  // First turn toward the doorway while staying at the bed edge, then walk forward
  // along the clear corridor. The facing direction follows the actual travel tangent,
  // so the character never appears to walk backward.
  const turn=smooth(20.15,20.62,t);
  const leave=smooth(20.62,22.55,t);
  const routeU=clamp(1-leave,.0001,.9999);
  const p=route.getPointAt(routeU);
  const tangent=route.getTangentAt(routeU).multiplyScalar(-1).normalize();
  const travelYaw=Math.atan2(tangent.x,tangent.z);
  person.position.copy(p);
  person.position.y+=Math.abs(Math.sin(t*8))*.022*leave;
  person.rotation.set(0,mix(Math.PI/2,travelYaw,turn),0);
 }
 const sleeping=t>9.5&&t<18.2;
 room.torso.scale.y=.52;
 room.torso.scale.z=sleeping?.23+.006*Math.sin(t*1.6):.23;
 // Keep the bed geometry unchanged during lying down: no extra mattress/quilt fades into view.
 // Smoke rises from the duck's beak during the night and gradually fades with dawn.
 const nightSmoke=1-smooth(.12,.72,day);
 room.smoke.update(dt,t,nightSmoke);
 // The duck stays the sole focal plane for the whole fixed-camera scene.
 if(bokeh&&bokeh.uniforms&&bokeh.uniforms.focus)bokeh.uniforms.focus.value=state.focus;
}

function disposeActiveBedCutscene(){
 cancelAnimationFrame(bedRAF);bedRAF=0;if(bedResize){bedResize();bedResize=null;}
 if(activeBedState){
  const state=activeBedState;activeBedState=null;
  state.room.smoke.dispose();state.composer.passes.forEach(pass=>{if(typeof pass.dispose==='function')pass.dispose()});state.composer.dispose();state.renderer.dispose();
  state.scene.traverse(o=>{if(o.geometry)o.geometry.dispose();if(o.material){const mats=Array.isArray(o.material)?o.material:[o.material];mats.forEach(m=>m.dispose())}});
 }
 const freshCanvas=document.createElement('canvas');freshCanvas.id='suisuiBedCutsceneCanvas';bedCanvas.replaceWith(freshCanvas);bedCanvas=freshCanvas;
 bedOverlay.classList.remove('active');bedOverlay.setAttribute('aria-hidden','true');bedOverlay.style.opacity='1';bedFade.style.transition='none';bedFade.style.opacity='1';
 window.__suisuiBedCutscenePlaying=false;window.__suisuiBedCutsceneRunning=null;skipBedCutscene=false;if(bedSkipButton){bedSkipButton.hidden=true;bedSkipButton.disabled=false;bedSkipButton.innerHTML='SKIP <span aria-hidden="true">→</span>';}
}
window.closeSuisuiBedCutscene=disposeActiveBedCutscene;

async function playSuisuiBedCutscene(){
 if(window.__suisuiBedCutsceneRunning)return window.__suisuiBedCutsceneRunning;
 window.__suisuiBedCutscenePlaying=true;
 skipBedCutscene=false;if(bedSkipButton){bedSkipButton.hidden=false;bedSkipButton.disabled=false;bedSkipButton.innerHTML='SKIP <span aria-hidden="true">→</span>';}
 window.__suisuiBedCutsceneRunning=(async()=>{
  // Transition out of the completed incense ritual through a soft full-screen
  // blackout. The cutscene is prepared only after the screen has turned fully black,
  // preventing the ritual scene or an unrendered canvas from flashing between scenes.
  bedOverlay.classList.add('active');bedOverlay.setAttribute('aria-hidden','false');
  bedOverlay.style.transition='none';bedOverlay.style.opacity='0';
  bedFade.style.transition='none';bedFade.style.opacity='1';
  await new Promise(resolve=>requestAnimationFrame(()=>requestAnimationFrame(resolve)));
  bedOverlay.style.transition='opacity .95s cubic-bezier(.35,0,.2,1)';bedOverlay.style.opacity='1';
  await wait(980);
  let state;
  try{state=createCutscene();activeBedState=state;}catch(error){console.error('Could not create the Three.js r160 bedroom scene:',error);throw error;}
  // Paint the true opening frame before removing the black curtain; otherwise the first
  // WebGL draw can happen after the fade and make the animation appear to pop in.
  const duration=23.0;let start=performance.now(),last=start;
  animateCutscene(state,0,0);state.composer.render();await wait(60);
  bedFade.style.transition='opacity 1.45s cubic-bezier(.2,.65,.3,1)';bedFade.style.opacity='0';
  await new Promise(resolve=>{
   const frame=now=>{
    const elapsed=skipBedCutscene?duration:(now-start)/1000,dt=Math.min(.05,(now-last)/1000);last=now;
    animateCutscene(state,elapsed,dt);state.composer.render();
    if(elapsed<duration){bedRAF=requestAnimationFrame(frame)}else resolve();
   };
   bedRAF=requestAnimationFrame(frame);
  });
  // Stop on the actual final bedroom-animation frame. Keep the cutscene canvas
  // visible and its scene alive; the Level 2 completion page is layered above it.
  // The original incense room must not reappear between the animation and the end page.
  // No final black fade is applied here: the last rendered bedroom frame remains frozen.
  window.__suisuiBedCutscenePlaying=true;
  window.__suisuiBedCutsceneRunning=null;skipBedCutscene=false;
  if(bedSkipButton){bedSkipButton.hidden=true;bedSkipButton.disabled=false;bedSkipButton.innerHTML='SKIP <span aria-hidden="true">→</span>';}
  return true;
 })().catch(error=>{if(activeBedState)disposeActiveBedCutscene();else{window.__suisuiBedCutscenePlaying=false;bedOverlay.classList.remove('active');bedOverlay.setAttribute('aria-hidden','true');bedOverlay.style.opacity='1';bedFade.style.transition='none';bedFade.style.opacity='1';window.__suisuiBedCutsceneRunning=null;}throw error});
 return window.__suisuiBedCutsceneRunning;
}
window.playSuisuiBedCutscene=playSuisuiBedCutscene;

window.__suisuiBedCutsceneModuleLoaded=true;window.__suisuiBedCutsceneModuleError=null;
