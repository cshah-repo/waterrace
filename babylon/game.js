'use strict';
const $=id=>document.getElementById(id);
const clamp=(x,a,b)=>x<a?a:x>b?b:x, lerp=(a,b,t)=>a+(b-a)*t;
const sstep=(a,b,x)=>{const t=clamp((x-a)/(b-a),0,1);return t*t*(3-2*t)};
const wrapA=a=>{while(a>Math.PI)a-=2*Math.PI;while(a<-Math.PI)a+=2*Math.PI;return a};
function fail(m){$('err').textContent+=m+'\n';console.error(m)}
function rng(seed){return()=>{seed|=0;seed=seed+0x6D2B79F5|0;let t=Math.imul(seed^seed>>>15,1|seed);t=t+Math.imul(t^t>>>7,61|t)^t;return((t^t>>>14)>>>0)/4294967296}}

/* ───────────────────────── math ───────────────────────── */
const V3={sub:(a,b)=>[a[0]-b[0],a[1]-b[1],a[2]-b[2]],add:(a,b)=>[a[0]+b[0],a[1]+b[1],a[2]+b[2]],
  mul:(a,s)=>[a[0]*s,a[1]*s,a[2]*s],dot:(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2],
  cross:(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]],
  norm:a=>{const l=Math.hypot(a[0],a[1],a[2])||1;return[a[0]/l,a[1]/l,a[2]/l]}};
const M4={
  id(){const o=new Float32Array(16);o[0]=o[5]=o[10]=o[15]=1;return o},
  persp(fov,asp,n,f){const t=1/Math.tan(fov/2),o=new Float32Array(16);o[0]=t/asp;o[5]=t;o[10]=(f+n)/(n-f);o[11]=-1;o[14]=2*f*n/(n-f);return o},
  look(e,c,u){const z=V3.norm(V3.sub(e,c)),x=V3.norm(V3.cross(u,z)),y=V3.cross(z,x);
    return new Float32Array([x[0],y[0],z[0],0,x[1],y[1],z[1],0,x[2],y[2],z[2],0,-V3.dot(x,e),-V3.dot(y,e),-V3.dot(z,e),1])},
  mul(a,b){const o=new Float32Array(16);for(let c=0;c<4;c++)for(let r=0;r<4;r++){let s=0;for(let k=0;k<4;k++)s+=a[k*4+r]*b[c*4+k];o[c*4+r]=s}return o},
  tr(x,y,z){const o=M4.id();o[12]=x;o[13]=y;o[14]=z;return o},
  sc(s){const o=M4.id();o[0]=o[5]=o[10]=s;return o},
  ry(a){const o=M4.id(),c=Math.cos(a),s=Math.sin(a);o[0]=c;o[2]=-s;o[8]=s;o[10]=c;return o},
  rx(a){const o=M4.id(),c=Math.cos(a),s=Math.sin(a);o[5]=c;o[6]=s;o[9]=-s;o[10]=c;return o},
  rz(a){const o=M4.id(),c=Math.cos(a),s=Math.sin(a);o[0]=c;o[1]=s;o[4]=-s;o[5]=c;return o},
  chain(...m){let o=m[0];for(let i=1;i<m.length;i++)o=M4.mul(o,m[i]);return o}
};

/* ───────────────────────── waves (shared by physics and shaders) ───────────────────────── */
const WAVES=[[1,.3,60,.55],[.6,-.8,38,.38],[-.3,1,23,.22],[.9,.5,13,.11],[-.7,.6,7.5,.05]].map((w,i)=>{
  const l=Math.hypot(w[0],w[1]),k=2*Math.PI/w[2];return{dx:w[0]/l,dz:w[1]/l,k,a:w[3],w:Math.sqrt(9.81*k),ph:i*1.7,lam:w[2]}});
const WSUM=WAVES.reduce((s,w)=>s+w.a,0);
let AMP=1,T=0;
function waveH(x,z,t){let h=0;for(const w of WAVES)h+=w.a*Math.sin(w.k*(w.dx*x+w.dz*z)-w.w*t+w.ph);return h*AMP}
function waveG(x,z,t){let gx=0,gz=0;for(const w of WAVES){const c=w.a*w.k*Math.cos(w.k*(w.dx*x+w.dz*z)-w.w*t+w.ph);gx+=c*w.dx;gz+=c*w.dz}return[gx*AMP,gz*AMP]}
const F=n=>n.toFixed(5);
const GL_WAVE_V='float waveH(vec2 p,float d){float h=0.;d=max(d,1.);\n'+WAVES.map(w=>
  `h+=${F(w.a)}*clamp(${F(w.lam/0.049)}/d-1.,0.,1.)*sin(${F(w.k)}*(${F(w.dx)}*p.x+${F(w.dz)}*p.y)-${F(w.w)}*uT+${F(w.ph)});`).join('\n')+'\nreturn h*uAmp;}';
const GL_WAVE_F='vec3 waveHG(vec2 p){float h=0.;vec2 g=vec2(0.);float a;\n'+WAVES.map(w=>
  `a=${F(w.k)}*(${F(w.dx)}*p.x+${F(w.dz)}*p.y)-${F(w.w)}*uT+${F(w.ph)};h+=${F(w.a)}*sin(a);g+=vec2(${F(w.dx)},${F(w.dz)})*(${F(w.a*w.k)}*cos(a));`).join('\n')+'\nreturn vec3(h,g)*uAmp;}';


/* ───────────────────────── Babylon.js setup ───────────────────────── */
const canvas=$('gl');
let engine=null;
try{engine=new BJS.Engine(canvas,false,{preserveDrawingBuffer:false,stencil:false,powerPreference:'high-performance'},false)}
catch(e){fail('This game needs WebGL, which this browser did not provide.');throw e}
let quality=1,W=0,Hh=0;
const SUN_DIR=V3.norm([0.62,0.36,0.52]);
const scene=new BJS.Scene(engine);
scene.useRightHandedSystem=true;
scene.clearColor=new BJS.Color4(0.55,0.86,1,1);
scene.fogMode=BJS.Scene.FOGMODE_EXP2;scene.fogDensity=1/1500;scene.fogColor=new BJS.Color3(0.62,0.8,0.96);
scene.setRenderingAutoClearDepthStencil(1,true,true,false);
const camera=new BJS.FreeCamera('cam',new BJS.Vector3(0,5,0),scene);
camera.minZ=0.4;camera.maxZ=9000;camera.fov=1.1;
const hemi=new BJS.HemisphericLight('hemi',new BJS.Vector3(0,1,0),scene);hemi.intensity=0.95;hemi.groundColor=new BJS.Color3(0.12,0.2,0.26);
const sun=new BJS.DirectionalLight('sun',new BJS.Vector3(-SUN_DIR[0],-SUN_DIR[1],-SUN_DIR[2]),scene);sun.intensity=1.5;sun.diffuse=new BJS.Color3(1,0.9,0.74);
const PIPE=new BJS.DefaultRenderingPipeline('fx',true,scene,[camera]);
PIPE.samples=4;PIPE.bloomEnabled=true;PIPE.bloomThreshold=0.75;PIPE.bloomWeight=0.45;PIPE.bloomKernel=48;PIPE.bloomScale=0.5;
PIPE.imageProcessingEnabled=true;PIPE.imageProcessing.toneMappingEnabled=true;
PIPE.imageProcessing.toneMappingType=BJS.ImageProcessingConfiguration.TONEMAPPING_ACES;PIPE.imageProcessing.exposure=0.9;PIPE.imageProcessing.contrast=1.25;
PIPE.chromaticAberrationEnabled=true;PIPE.chromaticAberration.aberrationAmount=6;
PIPE.grainEnabled=true;PIPE.grain.intensity=4;PIPE.grain.animated=true;

const OBJ_MAT=new BJS.StandardMaterial('obj',scene);
OBJ_MAT.specularColor=new BJS.Color3(0.3,0.3,0.3);OBJ_MAT.specularPower=48;OBJ_MAT.backFaceCulling=false;
OBJ_MAT.emissiveColor=new BJS.Color3(0.12,0.12,0.12);
function glowMat(name,c){const m=new BJS.StandardMaterial(name,scene);m.diffuseColor=new BJS.Color3(0,0,0);m.specularColor=new BJS.Color3(0,0,0);
  m.emissiveColor=new BJS.Color3(c[0],c[1],c[2]);m.backFaceCulling=false;return m}

/* ───────────────────────── shaders (GLSL ES 1.0, run through Babylon ShaderMaterial) ───────────────────────── */
const SHADER_COMMON=`
const vec3 L=vec3(${F(SUN_DIR[0])},${F(SUN_DIR[1])},${F(SUN_DIR[2])});
const vec3 SUN=vec3(1.0,0.90,0.74);
float hash(vec2 p){vec3 p3=fract(vec3(p.xyx)*.1031);p3+=dot(p3,p3.yzx+33.33);return fract((p3.x+p3.y)*p3.z);}
float noise(vec2 p){vec2 i=floor(p),f=fract(p);f=f*f*(3.-2.*f);
  return mix(mix(hash(i),hash(i+vec2(1,0)),f.x),mix(hash(i+vec2(0,1)),hash(i+vec2(1,1)),f.x),f.y);}
float fbm(vec2 p,int oct){float a=.5,s=0.;for(int i=0;i<8;i++){if(i>=oct)break;s+=a*noise(p);p=p*2.03+vec2(17.3,9.1);a*=.5;}return s;}
vec3 skyBase(vec3 d){float y=max(d.y,0.);
  vec3 c=mix(vec3(0.55,0.93,1.0),vec3(0.04,0.42,1.0),pow(y,0.48));
  float s=max(dot(d,L),0.);
  c+=SUN*(pow(s,5.)*0.20+pow(s,48.)*0.45);
  c=mix(c,vec3(1.0,0.80,0.92)+SUN*pow(s,8.)*0.35,pow(1.-y,10.)*0.55);
  return c;}
vec3 sky(vec3 d,float t,int oct){vec3 c=skyBase(d);
  if(d.y>0.004){vec2 p=d.xz/(d.y+0.11)*1.5+vec2(t*0.007,t*0.004);
    float n=fbm(p,oct);float cov=smoothstep(0.50,0.80,n);
    float n2=fbm(p+L.xz*0.22,oct);
    float lit=clamp((n-n2)*3.2+0.62,0.,1.);
    vec3 cc=mix(vec3(0.50,0.58,0.72),vec3(1.25,1.18,1.08),lit);
    cc+=SUN*pow(max(dot(d,L),0.),10.)*0.5*(1.-cov*0.6);
    c=mix(c,cc,cov*smoothstep(0.0,0.14,d.y)*0.92);}
  return c;}
vec3 fogged(vec3 c,vec3 V,float dist){float f=1.-exp(-dist*dist/(1500.*1500.));
  return mix(c,skyBase(normalize(vec3(-V.x,0.025,-V.z))),f);}
`;
const VS_SKY=`attribute vec3 position;uniform mat4 worldViewProjection;varying vec3 vDir;
void main(){vDir=position;gl_Position=worldViewProjection*vec4(position,1.);}`;
const FS_SKY=`precision highp float;varying vec3 vDir;uniform float uT;`+SHADER_COMMON+`
void main(){vec3 d=normalize(vDir);vec3 c=sky(d,uT,6);
  float s=dot(d,L);c+=SUN*(smoothstep(0.99935,0.9998,s)*34.+pow(max(s,0.),900.)*3.);
  gl_FragColor=vec4(c,1.);}`;

const VS_OCEAN=`precision highp float;attribute vec3 position;uniform mat4 viewProjection;uniform vec3 cameraPosition;uniform float uT,uAmp;varying vec3 vW;
`+GL_WAVE_V+`
void main(){vec2 p=position.xz+cameraPosition.xz;float h=waveH(p,length(position.xz));vW=vec3(p.x,h,p.y);gl_Position=viewProjection*vec4(vW,1.);}`;
const FS_OCEAN=`precision highp float;varying vec3 vW;uniform vec3 cameraPosition;uniform float uT,uAmp;uniform sampler2D uFoam,uGuide;uniform vec4 uIsl[8];uniform vec4 uBoat[4];
`+SHADER_COMMON+GL_WAVE_F+`
float rip(vec2 p){return noise(p*1.3+uT*vec2(.35,.22))+.5*noise(p*3.7-uT*vec2(.30,.45));}
void main(){
  vec2 p=vW.xz;vec3 toC=cameraPosition-vW;float dist=length(toC);vec3 V=toC/dist;
  vec3 w=waveHG(p);vec2 g=w.yz;
  for(int i=0;i<8;i++){float fi=float(i);float lam=4.2*pow(0.74,fi);float a=fi*2.399+0.7;vec2 d=vec2(cos(a),sin(a));
    float k=6.2832/lam;g+=d*(0.080*exp(-dist*0.05/lam))*cos(k*dot(d,p)-sqrt(9.8*k)*uT+fi*1.9);}
  float e=0.12;float r0=rip(p);
  g+=vec2(rip(p+vec2(e,0.))-r0,rip(p+vec2(0.,e))-r0)/e*(0.085*exp(-dist*0.010));
  vec2 fp=p*0.035+uT*vec2(.02,.013);float f0=noise(fp);
  g+=vec2(noise(fp+vec2(.05,0.))-f0,noise(fp+vec2(0.,.05))-f0)*0.9*smoothstep(60.,500.,dist);
  g*=mix(1.,0.5,smoothstep(200.,1800.,dist));
  vec3 N=normalize(vec3(-g.x,1.,-g.y));
  float ndv=max(dot(N,V),0.03);
  float Fr=0.02+0.98*pow(1.-ndv,5.);
  vec3 R=reflect(-V,N);R.y=abs(R.y)+0.015;R=normalize(R);
  vec3 refl=sky(R,uT,3);
  float sd=max(dot(R,L),0.);float rough=smoothstep(0.,650.,dist);
  vec3 spec=SUN*(pow(sd,mix(420.,70.,rough))*mix(11.,3.,rough));
  float shallow=0.,shore=0.;
  for(int i=0;i<8;i++){float d=length(p-uIsl[i].xy);float r=uIsl[i].z;
    shallow=max(shallow,1.-smoothstep(r*0.85,r*1.9+30.,d));
    shore=max(shore,1.-smoothstep(0.,4.5,abs(d-r-1.5-sin(uT*.7+float(i))*1.8)));}
  vec3 deep=vec3(0.0,0.14,0.62),turq=vec3(0.0,0.82,0.92);
  vec3 body=mix(deep,turq,shallow*0.9);
  float hn=w.x/(${F(WSUM)}*uAmp);
  float crest=smoothstep(-0.15,0.9,hn);
  float back=pow(max(dot(V.xz,-normalize(L.xz)),0.)*.5+.5,2.);
  body+=vec3(0.0,0.21,0.17)*crest*(0.30+0.85*back);
  body*=0.55+0.65*max(dot(N,L),0.);
  float shadow=0.;
  for(int i=0;i<4;i++){vec2 d=p-uBoat[i].xy+L.xz/L.y*(uBoat[i].w+0.4);float s=sin(uBoat[i].z),c=cos(uBoat[i].z);
    vec2 q=vec2(d.x*c-d.y*s,d.x*s+d.y*c);float el=length(vec2(q.x,q.y/2.1));
    shadow=max(shadow,(1.-smoothstep(.55,1.25,el))*0.55*(1.-smoothstep(0.,7.,uBoat[i].w)));}
  body*=1.-shadow;
  vec3 col=mix(body,refl*(1.-shadow*0.5),Fr)+spec*(1.-shadow);
  float wake=texture2D(uFoam,p/840.+0.5).a;
  float fn=fbm(p*0.55+uT*0.04,4);float fd=noise(p*5.+uT*.3)*.6+noise(p*13.)*.4;
  float cf=smoothstep(0.50,0.95,hn)*smoothstep(0.42,0.70,fn)*0.75;
  float wf=smoothstep(0.16,0.85,wake*(0.25+1.35*fd)+wake*wake*0.35)*0.92;
  float sf=shore*smoothstep(0.25,0.7,fd+fn*0.5);
  float foam=clamp(max(max(cf*(0.5+fd),wf),sf),0.,1.)*(1.-smoothstep(900.,2200.,dist));
  vec3 foamCol=vec3(0.93,0.97,1.0)*(0.55+0.75*max(dot(N,L),0.))*(1.-shadow*0.6);
  col=mix(col,foamCol,foam);
  vec4 gd=texture2D(uGuide,p/840.+0.5);float gf=(1.-smoothstep(260.,620.,dist))*(1.-foam*0.4);
  float pulse=0.5+0.5*cos(6.2832*(gd.g-uT*1.3));
  col+=vec3(0.15,0.95,1.0)*(gd.r*gd.a*gf*(0.55+2.2*pulse*pulse));
  col+=vec3(1.0,0.45,0.08)*(gd.b*gd.a*gf*0.55);
  col=fogged(col,V,dist);
  gl_FragColor=vec4(col,1.);}`;

const VS_PART=`attribute vec3 position;attribute vec2 uv;uniform mat4 viewProjection;uniform float uPS;varying float vA;
void main(){vec4 p=viewProjection*vec4(position,1.);gl_Position=p;gl_PointSize=clamp(uv.x*uPS/p.w,1.5,120.);vA=uv.y*smoothstep(1.2,4.,p.w);}`;
const FS_PART=`precision highp float;varying float vA;
void main(){vec2 q=gl_PointCoord*2.-1.;float r=dot(q,q);if(r>1.)discard;
  float a=(1.-r);gl_FragColor=vec4(vec3(1.05,1.10,1.16)*(0.85+0.3*(1.-q.y)),vA*a*a);}`;
/* ───────────────────────── mesh builder ───────────────────────── */
class MB{
  constructor(){this.d=[];this.m=null}
  push(p,n,c){if(this.m){const m=this.m;
      p=[m[0]*p[0]+m[4]*p[1]+m[8]*p[2]+m[12],m[1]*p[0]+m[5]*p[1]+m[9]*p[2]+m[13],m[2]*p[0]+m[6]*p[1]+m[10]*p[2]+m[14]];
      n=[m[0]*n[0]+m[4]*n[1]+m[8]*n[2],m[1]*n[0]+m[5]*n[1]+m[9]*n[2],m[2]*n[0]+m[6]*n[1]+m[10]*n[2]]}
    this.d.push(p[0],p[1],p[2],n[0],n[1],n[2],c[0],c[1],c[2])}
  surf(nu,nv,f,col){const Pp=[],C=[],N=[],id=(i,j)=>i*(nv+1)+j;
    for(let i=0;i<=nu;i++)for(let j=0;j<=nv;j++){const u=i/nu,v=j/nv,p=f(u,v);Pp.push(p);C.push(typeof col==='function'?col(u,v,p):col)}
    for(let i=0;i<=nu;i++)for(let j=0;j<=nv;j++){
      const a=Pp[id(Math.min(i+1,nu),j)],b=Pp[id(Math.max(i-1,0),j)],c=Pp[id(i,Math.min(j+1,nv))],d=Pp[id(i,Math.max(j-1,0))];
      const n=V3.cross(V3.sub(a,b),V3.sub(c,d)),l=Math.hypot(n[0],n[1],n[2]);N.push(l<1e-9?[0,1,0]:[n[0]/l,n[1]/l,n[2]/l])}
    for(let i=0;i<nu;i++)for(let j=0;j<nv;j++){const a=id(i,j),b=id(i+1,j),c=id(i,j+1),d=id(i+1,j+1);
      for(const k of[a,b,c,b,d,c])this.push(Pp[k],N[k],C[k])}}
  quad(a,b,c,d,col){const n=V3.norm(V3.cross(V3.sub(b,a),V3.sub(d,a)));for(const k of[a,b,d,b,c,d])this.push(k,n,col)}
  ell(c,r,col,nu=10,nv=14){this.surf(nu,nv,(u,v)=>{const t=u*Math.PI,p=v*2*Math.PI;
    return[c[0]+r[0]*Math.sin(t)*Math.cos(p),c[1]+r[1]*Math.cos(t),c[2]+r[2]*Math.sin(t)*Math.sin(p)]},col)}
  cyl(a,b,ra,rb,col,n=10,nu=1){const d=V3.sub(b,a),ax=V3.norm(d);
    const x=V3.norm(V3.cross(ax,Math.abs(ax[1])>0.9?[1,0,0]:[0,1,0])),y=V3.cross(ax,x);
    this.surf(nu,n,(u,v)=>{const r=lerp(ra,rb,u),t=v*2*Math.PI,c=Math.cos(t)*r,s=Math.sin(t)*r;
      return[a[0]+d[0]*u+x[0]*c+y[0]*s,a[1]+d[1]*u+x[1]*c+y[1]*s,a[2]+d[2]*u+x[2]*c+y[2]*s]},col)}
  /* converts the vertex-colour buffer into a Babylon mesh; used as an instance source (hidden itself) */
  build(){const n=this.d.length/9,pos=new Float32Array(n*3),nor=new Float32Array(n*3),col=new Float32Array(n*4),idx=new Uint32Array(n);
    for(let i=0;i<n;i++){const o=i*9;
      pos[i*3]=this.d[o];pos[i*3+1]=this.d[o+1];pos[i*3+2]=this.d[o+2];
      nor[i*3]=this.d[o+3];nor[i*3+1]=this.d[o+4];nor[i*3+2]=this.d[o+5];
      col[i*4]=this.d[o+6];col[i*4+1]=this.d[o+7];col[i*4+2]=this.d[o+8];col[i*4+3]=1;idx[i]=i}
    const m=new BJS.Mesh('mb',scene),vd=new BJS.VertexData();
    vd.positions=pos;vd.normals=nor;vd.colors=col;vd.indices=idx;vd.applyToMesh(m);
    m.material=OBJ_MAT;m.isVisible=false;m.renderingGroupId=1;return m}
}

/* ───────────────────────── course ───────────────────────── */
const CP=[[-80,-268],[60,-270],[260,-200],[310,-20],[200,90],[40,40],[-60,140],[40,260],[-140,300],[-300,200],[-330,-20],[-290,-180],[-200,-250]].map(p=>[p[0]*0.82,p[1]*0.82]);
let TX=[],TZ=[],DX=[],DZ=[],RX=[],RZ=[],M=0;
(function(){
  const n=CP.length,dense=[];
  for(let i=0;i<n;i++){const p0=CP[(i+n-1)%n],p1=CP[i],p2=CP[(i+1)%n],p3=CP[(i+2)%n];
    for(let s=0;s<80;s++){const t=s/80,t2=t*t,t3=t2*t;
      dense.push([0,1].map(k=>0.5*(2*p1[k]+(-p0[k]+p2[k])*t+(2*p0[k]-5*p1[k]+4*p2[k]-p3[k])*t2+(-p0[k]+3*p1[k]-3*p2[k]+p3[k])*t3)))}}
  const cum=[0];for(let i=1;i<=dense.length;i++){const a=dense[i-1],b=dense[i%dense.length];cum.push(cum[i-1]+Math.hypot(b[0]-a[0],b[1]-a[1]))}
  const len=cum[cum.length-1];M=Math.round(len/4);let j=0;
  for(let i=0;i<M;i++){const s=i/M*len;while(cum[j+1]<s)j++;const a=dense[j],b=dense[(j+1)%dense.length],t=(s-cum[j])/(cum[j+1]-cum[j]||1);
    TX.push(lerp(a[0],b[0],t));TZ.push(lerp(a[1],b[1],t))}
  for(let i=0;i<M;i++){const a=(i+1)%M,b=(i+M-1)%M,dx=TX[a]-TX[b],dz=TZ[a]-TZ[b],l=Math.hypot(dx,dz);
    DX.push(dx/l);DZ.push(dz/l);RX.push(-dz/l);RZ.push(dx/l)}
})();
const NB=10,BUOYS=[];
for(let i=0;i<NB;i++){const idx=Math.round(M*(0.075+0.875*i/(NB-1))),s=i%2?-1:1;
  BUOYS.push({idx,s,x:TX[idx]-RX[idx]*s*5,z:TZ[idx]-RZ[idx]*s*5})}
const OFF=new Float32Array(M);
for(let i=0;i<M;i++){let o=0;for(const b of BUOYS){let d=Math.abs(i-b.idx);d=Math.min(d,M-d);o+=b.s*8*Math.exp(-(d/11)*(d/11))}OFF[i]=o}
function distToTrack(x,z){let m=1e9;for(let i=0;i<M;i+=2){const d=Math.hypot(x-TX[i],z-TZ[i]);if(d<m)m=d}return m}

/* islands */
const ISL=[];
(function(){const r=rng(7);
  const tryAdd=(x,z,R,Hh)=>{const rs=R*Math.sqrt(1-Math.pow(2/Hh,1/1.6));
    if(distToTrack(x,z)<rs+88)return;for(const o of ISL)if(Math.hypot(x-o.x,z-o.z)<rs+o.rs+40)return;
    ISL.push({x,z,R,H:Hh,rs,s1:r()*6,s2:r()*6,s3:r()*6})};
  tryAdd(105,-105,78,30);tryAdd(-150,60,62,20);tryAdd(520,-260,120,60);tryAdd(-560,330,100,44);
  let g=0;while(ISL.length<8&&g++<4000){tryAdd((r()-.5)*1250,(r()-.5)*1250,36+r()*50,10+r()*22)}
})();

/* ramps and balloon pickups */
/* ramps sit on the straightest stretch near each target point, clear of the buoy gates */
const RAMPS=[0.22,0.52,0.81].map(f=>{const c=Math.round(M*f),span=Math.round(M*0.05);let best=c,bs=-2;
  for(let o=-span;o<=span;o++){const i=(c+o+M)%M;
    if(BUOYS.some(b=>{let d=Math.abs(i-b.idx);d=Math.min(d,M-d);return d<18}))continue;
    const a=(i-12+M)%M,e=(i+12)%M,s=DX[a]*DX[e]+DZ[a]*DZ[e];
    if(s>bs){bs=s;best=i}}
  return best});
/* balloons are unlimited for the player, so there are no pickups on the course */
const BALLOON_PICKS=[];
function buildRamps(){const mb=new MB(),col=[1,.85,.12],edge=[1,.22,.35];
  for(const r of RAMPS){const p=[TX[r],TZ[r]],d=[DX[r],DZ[r]],R=[RX[r],RZ[r]],Wd=14;
    const pt=(al,lat,h)=>[p[0]+d[0]*al+R[0]*lat,h,p[1]+d[1]*al+R[1]*lat];
    mb.quad(pt(-5,-Wd,0),pt(-5,Wd,0),pt(0,Wd,2.2),pt(0,-Wd,2.2),col);
    mb.quad(pt(0,-Wd,2.2),pt(0,Wd,2.2),pt(0,Wd,-0.6),pt(0,-Wd,-0.6),edge);
    for(const s of[-1,1])mb.quad(pt(-5,s*Wd,-0.6),pt(-5,s*Wd,0),pt(0,s*Wd,2.2),pt(0,s*Wd,-0.6),edge)}
  return mb.build()}
function buildBalloon(col){const mb=new MB();mb.ell([0,0,0],[0.45,0.55,0.45],col,8,12);
  mb.cyl([0,-0.55,0],[0,-0.95,0],0.05,0.04,[.95,.95,.95],6);return mb.build()}

/* ───────────────────────── models ───────────────────────── */
const WHITE=[.92,.93,.95],DARK=[.05,.055,.07],GREY=[.45,.47,.5],SKIN=[.80,.56,.42],VISOR=[.04,.1,.16];
const TEAMS=[
  {name:'YOU',c:[1.0,.72,.05],c2:[.06,.06,.08],vest:[1.0,.35,.05],helm:[1.0,.8,.1],css:'#ffd21a'},
  {name:'KAI',c:[.05,.55,.95],c2:[.95,.95,.95],vest:[.1,.3,.9],helm:[.9,.9,.95],css:'#3aa8ff'},
  {name:'MARA',c:[.92,.08,.35],c2:[.08,.08,.1],vest:[.9,.1,.5],helm:[.15,.15,.18],css:'#ff3f7a'},
  {name:'JUNO',c:[.25,.85,.2],c2:[.95,.95,.9],vest:[.2,.7,.25],helm:[.95,.95,.9],css:'#5fe04a'}];
function buildSki(t){
  const mb=new MB();
  const Wd=u=>0.56*(u<0.5?1:Math.sqrt(Math.max(0,1-Math.pow((u-0.5)/0.5,2.4))))*(0.80+0.20*sstep(0,0.22,u));
  const top=u=>0.26+0.10*Math.sin(Math.min(u*1.15,1)*Math.PI)+0.10*u*u;
  const bot=u=>0.25*(1-0.75*u*u*u);
  const sec=(u,v,s)=>{const a=v*Math.PI*2,c=Math.cos(a),sn=Math.sin(a),w=Wd(u)*s;
    return[w*Math.sign(c)*Math.pow(Math.abs(c),0.55),sn>=0?top(u)*Math.pow(sn,0.8)*s:-bot(u)*Math.pow(-sn,0.75)*s,-1.5+3.2*u]};
  mb.surf(40,36,(u,v)=>sec(u,v,1),(u,v,p)=>{const sn=Math.sin(v*2*Math.PI);
    if(sn<-0.03)return WHITE;if(sn<0.2)return t.c2;return(Math.abs(p[0])<0.11&&u>0.45)?t.c2:t.c});
  mb.surf(4,28,(u,v)=>sec(0,v,u),DARK);
  /* engine cowl and seat */
  mb.ell([0,0.37,0.5],[0.38,0.2,0.95],t.c,14,20);
  mb.ell([0,0.6,-0.25],[0.22,0.06,0.42],t.c2,10,10);
  mb.ell([0,0.50,0.78],[0.2,0.09,0.4],t.c2,10,14);
  mb.ell([0,0.44,-0.6],[0.21,0.21,0.78],DARK,12,16);
  mb.ell([0,0.6,-0.7],[0.16,0.045,0.45],[.12,.13,.16],8,12);
  mb.ell([0,0.66,-0.6],[0.19,0.03,0.6],DARK,8,12);
  /* steering column, bars, grips and gauge */
  mb.cyl([0,0.5,0.5],[0,0.86,0.3],0.1,0.065,DARK,12);
  mb.cyl([-0.36,0.86,0.29],[0.36,0.86,0.29],0.028,0.028,GREY,10);
  for(const s of[-1,1]){mb.cyl([s*0.3,0.86,0.29],[s*0.44,0.86,0.29],0.05,0.05,DARK,12,1);
    mb.ell([s*0.36,0.86,0.29],[0.07,0.04,0.04],DARK,8,10);
    mb.cyl([s*0.2,0.86,0.29],[s*0.2,0.86,0.36],0.02,0.02,GREY,6,1)}
  mb.ell([0,0.58,1.0],[0.1,0.09,0.12],DARK,8,10);
  mb.cyl([0,0.60,1.0],[0,0.68,1.5],0.06,0.045,GREY,10);
  mb.cyl([0,0.672,1.44],[0,0.683,1.52],0.065,0.065,[.1,.8,.95],10);
  /* windscreen and nose */
  mb.quad([-0.22,0.62,0.62],[0.22,0.62,0.62],[0.16,0.95,0.44],[-0.16,0.95,0.44],[.03,.06,.1]);
  mb.quad([-0.16,0.95,0.44],[0.16,0.95,0.44],[0.14,0.97,0.42],[-0.14,0.97,0.42],[.2,.45,.6]);
  mb.ell([0,0.36,1.5],[0.11,0.06,0.07],[1,.97,.8],8,10);
  mb.ell([0,0.3,1.56],[0.16,0.05,0.05],DARK,8,8);
  /* stern: intake grille, nozzle, grab rails */
  mb.ell([0,0.3,-1.5],[0.24,0.12,0.05],DARK,10,8);
  for(let k=-2;k<=2;k++)mb.ell([k*0.09,0.3,-1.53],[0.025,0.09,0.02],GREY,4,6);
  mb.cyl([0,0.26,-1.44],[0,0.26,-1.66],0.13,0.11,GREY,16,1);
  mb.cyl([0,0.26,-1.64],[0,0.26,-1.7],0.15,0.15,DARK,16,1);
  for(const s of[-1,1]){mb.cyl([s*0.36,0.5,-1.02],[s*0.34,0.72,-1.2],0.03,0.03,GREY,8,1);
    mb.ell([s*0.34,0.72,-1.2],[0.04,0.04,0.04],DARK,6,6)}
  /* hull trim: side stripe near the waterline */
  mb.ell([0,0.2,-1.15],[0.5,0.04,0.2],t.c2,8,8);
  return mb.build()}
function buildRider(t){
  const mb=new MB(),SUIT=t.vest,SPEEDO=t.c,SHD=[.07,.08,.12],GLOVE=[.1,.1,.12],BOOT=[.04,.04,.05];
  /* speedo briefs under the suit at the hips, with a team waistband */
  mb.ell([0,0.03,-0.05],[0.2,0.12,0.18],SPEEDO,14,14);
  mb.ell([0,0.11,-0.07],[0.19,0.05,0.17],t.c2,14,8);
  /* racing top: torso, chest, team stripe, race bib on the back */
  mb.cyl([0,0.08,-0.05],[0,0.56,0.18],0.2,0.2,SUIT,18,2);
  mb.ell([0,0.57,0.2],[0.25,0.13,0.17],SUIT,14,12);
  mb.ell([0,0.46,0.13],[0.205,0.035,0.19],t.c2,14,6);
  mb.quad([-0.12,0.5,-0.2],[0.12,0.5,-0.2],[0.12,0.3,-0.2],[-0.12,0.3,-0.2],t.c2);
  /* neck */
  mb.cyl([0,0.6,0.22],[0,0.7,0.26],0.075,0.07,SKIN,10,1);
  for(const s of[-1,1]){
    /* shoulder pad, long sleeve, glove */
    mb.ell([s*0.23,0.58,0.2],[0.1,0.085,0.1],SUIT,10,10);
    mb.cyl([s*0.25,0.55,0.2],[s*0.34,0.34,0.42],0.072,0.058,SUIT,12);
    mb.ell([s*0.34,0.34,0.42],[0.06,0.06,0.06],SUIT,8,8);
    mb.cyl([s*0.34,0.34,0.42],[s*0.3,0.24,0.6],0.058,0.046,SUIT,12);
    mb.ell([s*0.3,0.22,0.64],[0.065,0.058,0.08],GLOVE,10,10);
    /* race leggings and boots */
    mb.cyl([s*0.13,0.03,-0.03],[s*0.3,-0.02,0.42],0.105,0.085,SHD,12);
    mb.ell([s*0.3,-0.02,0.42],[0.085,0.085,0.085],SHD,10,10);
    mb.cyl([s*0.3,-0.02,0.42],[s*0.36,-0.32,0.22],0.082,0.06,SHD,12);
    mb.ell([s*0.36,-0.36,0.27],[0.072,0.07,0.13],BOOT,10,12);
    mb.ell([s*0.36,-0.42,0.3],[0.075,0.03,0.16],DARK,10,10)}
  /* pro helmet: shell, crown stripe, tinted visor, face */
  mb.ell([0,0.8,0.3],[0.15,0.165,0.165],t.helm,16,18);
  mb.cyl([0,0.935,0.34],[0,0.935,0.1],0.035,0.035,t.c2,8,1);
  mb.ell([0,0.8,0.43],[0.125,0.075,0.05],VISOR,12,10);
  mb.ell([0,0.72,0.38],[0.09,0.06,0.07],SKIN,8,8);
  return mb.build()}
function buildBuoy(col){const mb=new MB();
  mb.surf(12,18,(u,v)=>{const t=u*Math.PI,p=v*2*Math.PI;return[1.0*Math.sin(t)*Math.cos(p),0.25+0.95*Math.cos(t),1.0*Math.sin(t)*Math.sin(p)]},
    (u)=>(u>0.38&&u<0.52)?WHITE:col);
  mb.cyl([0,1.1,0],[0,2.5,0],0.5,0.12,col,12,3);mb.ell([0,2.7,0],[0.26,0.26,0.26],WHITE,8,10);return mb.build()}
function buildArrow(){const mb=new MB(),c=[1,1,1];
  for(const z of[-0.12,0.12]){mb.quad([-1.4,-0.4,z],[0.2,-0.4,z],[0.2,0.4,z],[-1.4,0.4,z],c);mb.quad([0.2,-1,z],[1.5,0,z],[1.5,0,z],[0.2,1,z],c)}
  return mb.build()}
function buildFloat(){const mb=new MB();mb.ell([0,0.15,0],[0.5,0.42,0.5],[1,.42,.08],8,12);mb.ell([0,0.52,0],[0.2,0.16,0.2],WHITE,6,8);return mb.build()}
function buildStatic(){
  const mb=new MB(),r=rng(31);
  for(const I of ISL){
    const f=(u,v)=>{const a=v*2*Math.PI,wob=1+0.10*Math.sin(3*a+I.s1)+0.06*Math.sin(5*a+I.s2),rr=u*I.R*wob;
      const y=I.H*Math.pow(1-u*u,1.6)*(1+0.28*Math.sin(2*a+I.s3)*u+0.10*Math.sin(7*a+I.s1)*u)-2.0+0.5*Math.sin(u*23+a*4)*u*(1-u);
      return[I.x+Math.cos(a)*rr,y,I.z+Math.sin(a)*rr]};
    mb.surf(26,48,f,(u,v,p)=>{const y=p[1],n=0.5+0.5*Math.sin(u*40+v*31);
      if(y<0.4)return[.98,.82,.30];if(y<1.8)return[1,.96,.52];
      const g=[.10+.10*n,.78+.14*n,.12];if(y<I.H*0.55)return g;return[lerp(g[0],.42,.6),lerp(g[1],.40,.6),lerp(g[2],.34,.6)]});
    const np=3+Math.floor(r()*4);
    for(let k=0;k<np;k++){const a=r(),u=0.3+r()*0.42,base=f(u,a);if(base[1]<1.5)continue;
      const hgt=6+r()*4,bend=1+r()*2.5;
      mb.m=M4.chain(M4.tr(base[0],base[1]-0.3,base[2]),M4.ry(r()*6.28));
      mb.surf(6,8,(s,v)=>{const t=v*2*Math.PI,rad=lerp(0.32,0.17,s);return[bend*s*s+Math.cos(t)*rad,hgt*s,Math.sin(t)*rad]},
        (s)=>(Math.floor(s*12)%2)?[.36,.26,.16]:[.30,.21,.13]);
      const crown=[bend,hgt,0];mb.ell([crown[0],crown[1]-0.1,0],[0.4,0.35,0.4],[.25,.2,.1],5,8);
      for(let l=0;l<8;l++){const la=l/8*6.28+r()*0.4,Ln=3.4+r()*1.4,dx=Math.cos(la),dz=Math.sin(la),dr=0.45+r()*0.3;
        mb.surf(7,2,(s,v)=>{const w=(v-0.5)*1.5*Math.pow(Math.sin(Math.PI*Math.min(s*0.92+0.08,1)),0.7);
          return[crown[0]+dx*Ln*s-dz*w,crown[1]+0.9*s-Ln*dr*s*s-Math.abs(w)*0.35,dz*Ln*s+dx*w]},
          (s,v)=>v===0.5?[.20,.52,.10]:[.10,.36+.1*s,.08])}
      mb.m=null}
  }
  /* start gate */
  const gx=TX[0],gz=TZ[0],rx=RX[0],rz=RZ[0],GW=27;
  for(const s of[-1,1]){const px=gx+rx*s*GW,pz=gz+rz*s*GW;
    mb.cyl([px,-5,pz],[px,11,pz],0.55,0.45,WHITE,12,8);
    mb.surf(8,12,(u,v)=>{const t=v*2*Math.PI;return[px+Math.cos(t)*0.58,-1+u*12,pz+Math.sin(t)*0.58]},(u)=>(Math.floor(u*8)%2)?[.95,.1,.1]:WHITE);
    mb.ell([px,11.4,pz],[0.9,0.9,0.9],[1,.75,.1],8,12)}
  const cols=36,rows=3;
  for(let i=0;i<cols;i++)for(let j=0;j<rows;j++){const a=-GW+i/cols*2*GW,b=-GW+(i+1)/cols*2*GW,y0=7.4+j,y1=y0+1;
    mb.quad([gx+rx*a,y0,gz+rz*a],[gx+rx*b,y0,gz+rz*b],[gx+rx*b,y1,gz+rz*b],[gx+rx*a,y1,gz+rz*a],((i+j)%2)?[.04,.04,.05]:WHITE)}
  return mb.build()}
const MESH={ski:TEAMS.map(buildSki),rider:TEAMS.map(buildRider),buoyR:buildBuoy([.95,.07,.05]),buoyY:buildBuoy([1,.78,.02]),
  arrow:buildArrow(),float:buildFloat(),stat:buildStatic(),ramps:buildRamps(),balloon:buildBalloon([1,.3,.72])};
const FLOATS=[];for(let i=5;i<M;i+=9)for(const s of[-1,1])FLOATS.push([TX[i]+RX[i]*s*46,TZ[i]+RZ[i]*s*46]);


/* course guide painted on the water: chase-light chevrons + edge lines (drawn once to a 2D canvas) */
const GUIDE_CANVAS=(function(){const c=document.createElement('canvas');c.width=c.height=2048;const x=c.getContext('2d');
  const tp=(wx,wz)=>[(wx/840+0.5)*2048,(wz/840+0.5)*2048];x.lineCap='round';x.lineJoin='round';
  x.strokeStyle='rgb(0,0,255)';x.lineWidth=2.2;x.setLineDash([14,10]);
  for(const s of[-1,1]){x.beginPath();for(let i=0;i<=M;i++){const k=i%M,q=tp(TX[k]+RX[k]*s*46,TZ[k]+RZ[k]*s*46);i?x.lineTo(q[0],q[1]):x.moveTo(q[0],q[1])}x.stroke()}
  x.setLineDash([]);x.lineWidth=4.6;let n=0;
  for(let i=0;i<M;i+=3,n++){x.strokeStyle='rgb(255,'+Math.round((n%6)/6*255)+',0)';
    const a=tp(TX[i]-DX[i]*1.6+RX[i]*4.2,TZ[i]-DZ[i]*1.6+RZ[i]*4.2),b=tp(TX[i]+DX[i]*2.4,TZ[i]+DZ[i]*2.4),d=tp(TX[i]-DX[i]*1.6-RX[i]*4.2,TZ[i]-DZ[i]*1.6-RZ[i]*4.2);
    x.beginPath();x.moveTo(a[0],a[1]);x.lineTo(b[0],b[1]);x.lineTo(d[0],d[1]);x.stroke()}
  return c})();
/* textures: invertY is off so canvas row = (z/840+0.5) matches the shader's sampling coordinates */
const GUIDE_TEX=new BJS.DynamicTexture('guide',{width:2048,height:2048},scene,false);
GUIDE_TEX.getContext().drawImage(GUIDE_CANVAS,0,0);GUIDE_TEX.update(false);GUIDE_TEX.hasAlpha=true;
GUIDE_TEX.wrapU=BJS.Texture.CLAMP_ADDRESSMODE;GUIDE_TEX.wrapV=BJS.Texture.CLAMP_ADDRESSMODE;

/* foam: splats are painted into a 512px canvas each frame and faded (replaces the GL reverse-subtract pass) */
const FOAM_N=512;
const FOAM_TEX=new BJS.DynamicTexture('foam',{width:FOAM_N,height:FOAM_N},scene,false);
FOAM_TEX.hasAlpha=true;FOAM_TEX.wrapU=BJS.Texture.CLAMP_ADDRESSMODE;FOAM_TEX.wrapV=BJS.Texture.CLAMP_ADDRESSMODE;
const FOAM_CTX=FOAM_TEX.getContext();FOAM_CTX.clearRect(0,0,FOAM_N,FOAM_N);FOAM_TEX.update(false);
function updateFoam(dt){const c=FOAM_CTX,N=FOAM_N;
  c.globalCompositeOperation='destination-out';c.fillStyle='rgba(0,0,0,'+(1-Math.pow(0.975,dt*60)).toFixed(4)+')';c.fillRect(0,0,N,N);
  c.globalCompositeOperation='lighter';
  for(let i=0;i<SPL.length;i+=4){const x=(SPL[i]/840+0.5)*N,y=(SPL[i+1]/840+0.5)*N,r=Math.max(1,SPL[i+2]*N/840),w=SPL[i+3];
    const g=c.createRadialGradient(x,y,0,x,y,r);
    g.addColorStop(0,'rgba(255,255,255,'+w+')');g.addColorStop(0.15,'rgba(255,255,255,'+w+')');g.addColorStop(1,'rgba(255,255,255,0)');
    c.fillStyle=g;c.fillRect(x-r,y-r,2*r,2*r)}
  c.globalCompositeOperation='source-over';SPL.length=0;FOAM_TEX.update(false)}

/* ocean: a polar grid centred on the camera; the vertex shader applies the wave function */
const OCEAN_MAT=new BJS.ShaderMaterial('ocean',scene,{vertexSource:VS_OCEAN,fragmentSource:FS_OCEAN},
  {attributes:['position'],uniforms:['viewProjection','cameraPosition','uT','uAmp','uIsl','uBoat'],samplers:['uFoam','uGuide'],needAlphaBlending:false});
OCEAN_MAT.backFaceCulling=false;OCEAN_MAT.setTexture('uFoam',FOAM_TEX);OCEAN_MAT.setTexture('uGuide',GUIDE_TEX);
const OCEAN_MESH=(function(){const NR=420,NS=256,pos=new Float32Array(NR*NS*3),ix=new Uint32Array((NR-1)*NS*6);
  for(let j=0;j<NR;j++){const r=j===0?0:0.35*Math.pow(1.02354,j-1);
    for(let i=0;i<NS;i++){const a=i/NS*2*Math.PI,k=(j*NS+i)*3;pos[k]=Math.cos(a)*r;pos[k+1]=0;pos[k+2]=Math.sin(a)*r}}
  let k=0;for(let j=0;j<NR-1;j++)for(let i=0;i<NS;i++){const a=j*NS+i,b=j*NS+(i+1)%NS,c=a+NS,d=b+NS;ix[k++]=a;ix[k++]=c;ix[k++]=b;ix[k++]=b;ix[k++]=c;ix[k++]=d}
  const m=new BJS.Mesh('ocean',scene),vd=new BJS.VertexData();vd.positions=pos;vd.indices=ix;vd.applyToMesh(m);
  m.material=OCEAN_MAT;m.alwaysSelectAsActiveMesh=true;m.renderingGroupId=1;return m})();

/* sky: a dome that follows the camera, drawn first in its own group */
const SKY_MAT=new BJS.ShaderMaterial('sky',scene,{vertexSource:VS_SKY,fragmentSource:FS_SKY},{attributes:['position'],uniforms:['worldViewProjection','uT']});
SKY_MAT.backFaceCulling=false;SKY_MAT.disableDepthWrite=true;
const SKY_MESH=BJS.MeshBuilder.CreateSphere('sky',{diameter:8000,segments:16},scene);
SKY_MESH.material=SKY_MAT;SKY_MESH.infiniteDistance=true;SKY_MESH.alwaysSelectAsActiveMesh=true;SKY_MESH.renderingGroupId=0;

/* scene objects: instances of the MB-built source meshes, each placed by a matrix each frame */
const inst=(src,name)=>{const i=src.createInstance(name);i.renderingGroupId=1;return i};
const NODE={stat:inst(MESH.stat,'stat'),ramps:inst(MESH.ramps,'ramps'),
  ski:MESH.ski.map((m,i)=>inst(m,'ski'+i)),rider:MESH.rider.map((m,i)=>inst(m,'rider'+i)),
  buoy:BUOYS.map(b=>inst(b.s>0?MESH.buoyR:MESH.buoyY,'buoy')),
  floats:FLOATS.map(()=>inst(MESH.float,'float')),bal:[]};
const ARROW={r:MESH.arrow.clone('arrowR'),y:MESH.arrow.clone('arrowY')};
ARROW.r.material=glowMat('arR',[1,.12,.08]);ARROW.y.material=glowMat('arY',[1,.75,.05]);
for(const a of[ARROW.r,ARROW.y]){a.isVisible=true;a.renderingGroupId=1;a.setEnabled(false)}
function balNode(i){while(NODE.bal.length<=i)NODE.bal.push(inst(MESH.balloon,'bal'));return NODE.bal[i]}
const _s=new BJS.Vector3(),_p=new BJS.Vector3(),_q=new BJS.Quaternion();
/* m is a column-major 4x4 from M4; Babylon reads the same array as a row-vector matrix, so decompose it directly */
function place(node,m){BJS.Matrix.FromArray(m).decompose(_s,_q,_p);node.position.copyFrom(_p);
  if(!node.rotationQuaternion)node.rotationQuaternion=new BJS.Quaternion();node.rotationQuaternion.copyFrom(_q);node.scaling.copyFrom(_s)}
/* ───────────────────────── particles & foam splats ───────────────────────── */
const PMAX=9000,PD=new Float32Array(PMAX*10),PBUF=new Float32Array((PMAX+800)*5);let pHead=0;
function emit(x,y,z,vx,vy,vz,life,size,al){if(al===undefined){if(Math.random()<0.3){size*=3.2;al=0.13;life*=1.3;vy*=0.7}else{size*=0.42;al=0.85}}const i=(pHead++%PMAX)*10;PD[i+9]=al;PD[i]=x;PD[i+1]=y;PD[i+2]=z;PD[i+3]=vx;PD[i+4]=vy;PD[i+5]=vz;PD[i+6]=life;PD[i+7]=life;PD[i+8]=size}
/* spectators: boats with riders anchored in the infield, turned to face the nearest stretch of track */
const SPECT=(function(){const r=rng(99),out=[];
  let cx=0,cz=0;for(let i=0;i<M;i++){cx+=TX[i];cz+=TZ[i]}cx/=M;cz/=M;
  const inside=(x,z)=>{let c=false;for(let i=0,j=M-1;i<M;j=i++){const xi=TX[i],zi=TZ[i],xj=TX[j],zj=TZ[j];
    if((zi>z)!==(zj>z)&&x<(xj-xi)*(z-zi)/(zj-zi)+xi)c=!c}return c};
  for(let g=0;g<5000&&out.length<22;g++){const x=cx+(r()-.5)*420,z=cz+(r()-.5)*420;
    if(!inside(x,z)||distToTrack(x,z)<55)continue;
    if(ISL.some(I=>Math.hypot(x-I.x,z-I.z)<I.rs+12))continue;
    let bi=0,bd=1e9;for(let i=0;i<M;i+=2){const q=Math.hypot(x-TX[i],z-TZ[i]);if(q<bd){bd=q;bi=i}}
    out.push({x,z,th:Math.atan2(TX[bi]-x,TZ[bi]-z),k:out.length%4,ph:r()*6.28})}
  return out})();
const SPEC_SKI=SPECT.map((s,i)=>inst(MESH.ski[s.k],'spS'+i));
const SPEC_RIDER=SPECT.map((s,i)=>inst(MESH.rider[s.k],'spR'+i));
function placeSpectators(){SPECT.forEach((s,i)=>{const y=waveH(s.x,s.z,T);
  const m=M4.chain(M4.tr(s.x,y,s.z),M4.ry(s.th),M4.rz(Math.sin(T*1.3+s.ph)*0.03));
  place(SPEC_SKI[i],m);
  place(SPEC_RIDER[i],M4.chain(m,M4.tr(0,0.64,-0.35),M4.rx(-0.2+Math.sin(T*2+s.ph)*0.08)))})}
let SPL=[];
function splat(x,z,r,i){if(SPL.length<4096*4)SPL.push(x,z,r,i)}
/* particles: one point-cloud mesh; unused slots are parked far below the world and clipped */
const PART_CAP=PMAX+800;
const PPOS=new Float32Array(PART_CAP*3),PUV=new Float32Array(PART_CAP*2);
for(let i=0;i<PART_CAP;i++)PPOS[i*3+1]=-1e6;
const PART_MAT=new BJS.ShaderMaterial('parts',scene,{vertexSource:VS_PART,fragmentSource:FS_PART},
  {attributes:['position','uv'],uniforms:['viewProjection','uPS'],needAlphaBlending:true});
PART_MAT.pointsCloud=true;PART_MAT.pointSize=2;PART_MAT.disableDepthWrite=true;PART_MAT.backFaceCulling=false;
const PART_MESH=new BJS.Mesh('parts',scene);
const partVD=new BJS.VertexData();partVD.positions=PPOS;partVD.uvs=PUV;partVD.applyToMesh(PART_MESH,true);
PART_MESH.material=PART_MAT;PART_MESH.alwaysSelectAsActiveMesh=true;PART_MESH.renderingGroupId=1;PART_MESH.isUnIndexed=true;
let prevN=0;
function stepParticles(dt){
  let n=0;
  for(let i=0;i<PMAX;i++){const o=i*10;if(PD[o+6]<=0)continue;
    PD[o+6]-=dt;PD[o+4]-=9.0*dt;const dr=1-0.9*dt;PD[o+3]*=dr;PD[o+5]*=dr;PD[o]+=PD[o+3]*dt;PD[o+1]+=PD[o+4]*dt;PD[o+2]+=PD[o+5]*dt;
    const k=Math.max(PD[o+6],0)/PD[o+7];const p=n*3,u=n*2;
    PPOS[p]=PD[o];PPOS[p+1]=PD[o+1];PPOS[p+2]=PD[o+2];PUV[u]=PD[o+8]*(1.6-0.9*k);PUV[u+1]=Math.min(1,k*2.2)*PD[o+9];n++}
  for(const s of shots){if(n>=PART_CAP)break;for(let k=0;k<2;k++){const o=k*0.0065,p=n*3,u=n*2;
    PPOS[p]=s.x-s.vx*o;PPOS[p+1]=s.y-s.vy*o;PPOS[p+2]=s.z-s.vz*o;PUV[u]=0.26+0.3*(1.6-s.life);PUV[u+1]=0.8;n++}}
  for(let i=n;i<prevN;i++){PPOS[i*3+1]=-1e6;PUV[i*2]=0;PUV[i*2+1]=0}
  prevN=n;
  PART_MESH.updateVerticesData(BJS.VertexBuffer.PositionKind,PPOS);
  PART_MESH.updateVerticesData(BJS.VertexBuffer.UVKind,PUV);
  return n}
/* ───────────────────────── audio ───────────────────────── */
const AU={ctx:null,muted:false,
  init(){if(this.ctx)return;try{const C=new(window.AudioContext||window.webkitAudioContext)();this.ctx=C;
      this.master=C.createGain();this.master.gain.value=0.7;this.master.connect(C.destination);
      this.o1=C.createOscillator();this.o1.type='sawtooth';this.o2=C.createOscillator();this.o2.type='square';
      this.lp=C.createBiquadFilter();this.lp.type='lowpass';this.lp.Q.value=2;this.eg=C.createGain();this.eg.gain.value=0;
      this.o1.connect(this.lp);this.o2.connect(this.lp);this.lp.connect(this.eg);this.eg.connect(this.master);this.o1.start();this.o2.start();
      const buf=C.createBuffer(1,C.sampleRate*2,C.sampleRate),d=buf.getChannelData(0);for(let i=0;i<d.length;i++)d[i]=Math.random()*2-1;this.nbuf=buf;
      const src=C.createBufferSource();src.buffer=buf;src.loop=true;this.bp=C.createBiquadFilter();this.bp.type='bandpass';this.bp.frequency.value=1100;this.bp.Q.value=0.5;
      this.ng=C.createGain();this.ng.gain.value=0;src.connect(this.bp);this.bp.connect(this.ng);this.ng.connect(this.master);this.hp=C.createBiquadFilter();this.hp.type='highpass';this.hp.frequency.value=2800;this.sg=C.createGain();this.sg.gain.value=0;src.connect(this.hp);this.hp.connect(this.sg);this.sg.connect(this.master);src.start()}catch(e){this.ctx=null}},
  update(speed,thr,air,fire){if(!this.ctx)return;const t=this.ctx.currentTime;this.sg.gain.setTargetAtTime(fire?0.16:0,t,0.03);const f=52+speed*4.4+(air?28:0)+thr*8;
    this.o1.frequency.setTargetAtTime(f,t,0.06);this.o2.frequency.setTargetAtTime(f*0.5,t,0.06);
    this.lp.frequency.setTargetAtTime(260+speed*42+thr*200,t,0.08);this.eg.gain.setTargetAtTime(0.035+thr*0.045,t,0.08);
    this.ng.gain.setTargetAtTime(air?0.012:Math.min(0.22,speed*0.0065),t,0.1)},
  idle(){if(!this.ctx)return;const t=this.ctx.currentTime;this.eg.gain.setTargetAtTime(0,t,0.2);this.sg.gain.setTargetAtTime(0,t,0.05);this.ng.gain.setTargetAtTime(0.03,t,0.3)},
  beep(f,dur,vol=0.2,type='sine'){if(!this.ctx)return;const C=this.ctx,o=C.createOscillator(),g=C.createGain();o.type=type;o.frequency.value=f;
    g.gain.setValueAtTime(vol,C.currentTime);g.gain.exponentialRampToValueAtTime(0.001,C.currentTime+dur);o.connect(g);g.connect(this.master);o.start();o.stop(C.currentTime+dur)},
  splash(v){if(!this.ctx)return;const C=this.ctx,s=C.createBufferSource(),f=C.createBiquadFilter(),g=C.createGain();s.buffer=this.nbuf;f.type='lowpass';
    f.frequency.setValueAtTime(2600,C.currentTime);f.frequency.exponentialRampToValueAtTime(300,C.currentTime+0.5);
    g.gain.setValueAtTime(Math.min(0.5,0.15+v*0.3),C.currentTime);g.gain.exponentialRampToValueAtTime(0.001,C.currentTime+0.6);
    s.connect(f);f.connect(g);g.connect(this.master);s.start(0,Math.random());s.stop(C.currentTime+0.65)},
  toggle(){this.muted=!this.muted;if(this.ctx)this.master.gain.value=this.muted?0:0.7}};

/* ───────────────────────── game state ───────────────────────── */
let LAPS=3;const BASE_V=27,FLOW_V=1.45,RAM_V=30;
const POINTS={soak:30,balloonDirect:150,balloonSplash:50,ram:100,airPerSec:60};
const PLACE_PTS=[1000,700,350,100];
function award(b,pts){if(pts>0)b.score+=pts}
let boats=[],state='title',cd=0,raceT=0,lapStart=0,bestLap=0,lastLapT=0,nb=0,buoyLap=0,wrongT=0,resultsT=0,finishOrder=[];
let stored=null;try{stored=JSON.parse(localStorage.getItem('swellbreaker')||'null')}catch(e){}
function resetRace(){
  boats=[];const lanes=[-3.5,-10.5,3.5,10.5],skills=[1,1.16,1.11,1.06];
  for(let i=0;i<4;i++){const s=M-6,x=TX[s]+RX[s]*lanes[i],z=TZ[s]+RZ[s]*lanes[i];
    boats.push({i,player:i===0,x,z,y:0,vx:0,vz:0,vy:0,th:Math.atan2(DX[s],DZ[s]),pitch:0,roll:0,steer:0,seg:s,lap:-1,prog:-6,lat:lanes[i],
      air:0,lastH:waveH(x,z,T),flow:0,vmax:BASE_V,skill:skills[i],lane:[0,-4,4,0][i],fin:false,finT:0,thr:0,spray:0,ys:0,tank:1,lock:false,firing:false,fireAcc:0,wet:0,score:0,balloons:0,bcool:0,flipT:0,flipDir:1,rampCool:0,rampJump:false,jumpT:0})}
  shots.length=0;BALLOONS.length=0;BALLOON_PICKS.forEach(p=>p.t=0);
  raceT=0;lapStart=0;lastLapT=0;nb=0;buoyLap=0;wrongT=0;finishOrder=[];AMP=1;ampT=1;
}
let ampT=1;
const keys={};let tSteer=0,tBrake=false,tFire=false,touchMode=false;
addEventListener('keydown',e=>{keys[e.code]=true;
  if(['ArrowUp','ArrowDown','ArrowLeft','ArrowRight','Space'].includes(e.code))e.preventDefault();
  if(e.code==='KeyM')AU.toggle();
  if(e.code==='KeyE'&&state==='race')throwBalloon(boats[0]);
  if(e.code==='KeyR'&&state!=='title')startRace();
  if(state==='title'&&['Digit1','Digit2','Digit3'].includes(e.code))setLaps(+e.code.slice(-1));
  if((e.code==='Enter'||e.code==='Space')&&(state==='title'||(state==='done'&&resultsT>2.5)))startRace()});
addEventListener('keyup',e=>{keys[e.code]=false});
addEventListener('blur',()=>{for(const k in keys)keys[k]=false});
function bindTouch(id,down,up){const el=$(id);el.addEventListener('pointerdown',e=>{e.preventDefault();el.setPointerCapture(e.pointerId);down()});
  for(const ev of['pointerup','pointercancel'])el.addEventListener(ev,e=>{e.preventDefault();up()})}
bindTouch('tl',()=>tSteer=-1,()=>{if(tSteer<0)tSteer=0});bindTouch('tr',()=>tSteer=1,()=>{if(tSteer>0)tSteer=0});bindTouch('tb',()=>tBrake=true,()=>tBrake=false);bindTouch('tf',()=>tFire=true,()=>tFire=false);bindTouch('tt',()=>{if(state==='race')throwBalloon(boats[0])},()=>{});
addEventListener('touchstart',()=>{if(!touchMode){touchMode=true;document.body.classList.add('touch')}},{passive:true});
if(matchMedia('(pointer:coarse)').matches){touchMode=true;quality=0.8;document.body.classList.add('touch')}
function startRace(){AU.init();if(AU.ctx&&AU.ctx.state==='suspended')AU.ctx.resume();resetRace();state='count';cd=3.2;lastCd=4;
  $('title').classList.add('hidden');$('results').classList.add('hidden');$('hud').classList.remove('hidden');$('warn').textContent='';camSnap=true}
$('start').addEventListener('click',startRace);$('again').addEventListener('click',startRace);
function setLaps(n){LAPS=clamp(n,1,3);$('lapV').textContent=LAPS;$('ttl').textContent='CORAL CIRCUIT · '+LAPS+(LAPS===1?' LAP':' LAPS');
  $('lapUp').disabled=LAPS>=3;$('lapDn').disabled=LAPS<=1;$('lapOf').textContent=' / '+LAPS}
$('lapUp').addEventListener('click',()=>setLaps(LAPS+1));$('lapDn').addEventListener('click',()=>setLaps(LAPS-1));setLaps(LAPS);

let msgT=0;
function msg(t,color,dur=1.2,big=false){const m=$('msg');m.textContent=t;m.style.color=color||'#fff';m.classList.toggle('big',big);m.style.opacity=1;msgT=dur}
const fmt=t=>{const m=Math.floor(t/60),s=t-m*60;return m+':'+(s<10?'0':'')+s.toFixed(2)};
const ORD=['st','nd','rd','th'];

/* ───────────────────────── simulation ───────────────────────── */
function aiInput(b){
  const sp=Math.hypot(b.vx,b.vz),la=Math.round(5+sp*0.22),idx=(b.seg+la)%M;
  const off=OFF[idx]+b.lane+Math.sin(T*0.3+b.i*2)*1.5;
  const want=Math.atan2(TX[idx]+RX[idx]*off-b.x,TZ[idx]+RZ[idx]*off-b.z),d=wrapA(want-b.th);
  return{steer:clamp(-d*2.4,-1,1),thr:Math.abs(d)>0.6?0.55:1,brake:0}}
function playerInput(){
  let s=(keys.ArrowRight||keys.KeyD?1:0)-(keys.ArrowLeft||keys.KeyA?1:0);if(tSteer)s=tSteer;
  const brake=(keys.ArrowDown||keys.KeyS||tBrake)?1:0;
  const thr=brake?0:((keys.ArrowUp||keys.KeyW||touchMode)?1:0);
  return{steer:s,thr,brake,fire:!!(keys.Space||keys.KeyF||keys.ShiftLeft||keys.ShiftRight||tFire)}}
function landSplash(b,str){
  const n=Math.round(60+160*str);
  for(let k=0;k<n;k++){const a=Math.random()*6.283,r=0.4+Math.random()*1.2,sp=2+Math.random()*7*str;
    emit(b.x+Math.cos(a)*r,b.y+0.1,b.z+Math.sin(a)*r,b.vx*0.35+Math.cos(a)*sp,2.5+Math.random()*7*str,b.vz*0.35+Math.sin(a)*sp,0.6+Math.random()*0.7,0.22+Math.random()*0.45)}
  splat(b.x,b.z,2.6+2*str,0.75);if(b.player)AU.splash(str)}
function stepBoat(b,dt,inp,frozen){
  if(b.flipT>0){b.flipT-=dt;inp={steer:0,thr:0,brake:0}}
  b.rampCool=Math.max(0,b.rampCool-dt);
  const h0=waveH(b.x,b.z,T),contact=b.y<h0+0.3;
  b.steer+=(inp.steer-b.steer)*Math.min(1,dt*7);
  const sn=Math.sin(b.th),cs=Math.cos(b.th);
  let vf=b.vx*sn+b.vz*cs,vl=b.vx*cs-b.vz*sn;
  const thr=frozen?0:inp.thr;b.thr=thr;
  if(contact){
    if(thr>0)vf+=thr*13*(1-vf/b.vmax)*dt;else vf-=0.35*vf*dt;
    if(inp.brake&&!frozen)vf-=(vf>0?15:6*(1+vf/8))*dt;
    if(frozen)vf-=vf*2*dt;
    vl*=Math.exp(-4.3*dt);vf-=vf*b.wet*0.55*dt;b.th+=Math.sin(T*21+b.i*2)*b.wet*0.5*dt;
    if(Math.abs(b.lat)>48){const s=Math.sign(b.lat),pull=3+(Math.abs(b.lat)-48)*0.8;
      b.vx-=RX[b.seg]*s*pull*dt;b.vz-=RZ[b.seg]*s*pull*dt}
    const turn=1.8*clamp(Math.abs(vf)/7,0.12,1)*(1-0.32*clamp(vf/36,0,1))*(thr>0.1?1:0.6);
    b.vx=sn*vf+cs*vl;b.vz=cs*vf-sn*vl;
    b.th-=b.steer*turn*dt*(vf<-0.5?-1:1);
  }else b.th-=b.steer*0.45*dt;
  /* course limits */
  if(Math.abs(b.lat)>62){const s=Math.sign(b.lat),k=(Math.abs(b.lat)-62)*4*dt;b.vx-=RX[b.seg]*s*k;b.vz-=RZ[b.seg]*s*k}
  b.x+=b.vx*dt;b.z+=b.vz*dt;
  /* vertical */
  const h=waveH(b.x,b.z,T+dt),hv=(h-b.lastH)/dt;b.lastH=h;
  const sub=(h+0.3-b.y)/0.3;let ay=-9.81;
  if(sub>0){ay+=9.81*Math.min(sub,3.5);const rel=b.vy-hv;b.vy-=rel*(rel<0?8:3)*Math.min(sub,1)*dt;
    if(b.air>0.3){const str=clamp(-(b.vy-hv)/7,0.15,1.3);landSplash(b,str);
      const f=1-0.05*str;b.vx*=f;b.vz*=f}
    if(b.rampJump&&b.air>0.3){b.rampJump=false;const ap=Math.round(b.jumpT*POINTS.airPerSec);award(b,ap);if(b.player)msg('AIR +'+ap,'#ffd83a',1.1)}
    b.air=0}else{b.air+=dt;if(b.rampJump)b.jumpT+=dt}
  b.vy+=ay*dt;b.y+=b.vy*dt;
  if(b.y<h-0.8){b.y=h-0.8;if(b.vy<hv)b.vy=hv}
  /* attitude */
  if(b.flipT>0){b.pitch+=(0-b.pitch)*Math.min(1,dt*6);b.roll+=((b.flipT>0.6?b.flipDir*Math.PI:0)-b.roll)*Math.min(1,dt*6)}
  else if(sub>0){const g=waveG(b.x,b.z,T),sf=g[0]*sn+g[1]*cs,sl=g[0]*cs-g[1]*sn;
    const tp=Math.atan(sf)*0.9+0.05*thr+0.03*clamp(vf/20,0,1),tr=Math.atan(sl)*0.8+b.steer*0.42*clamp(vf/14,0,1);
    b.pitch+=(tp-b.pitch)*Math.min(1,dt*8);b.roll+=(tr-b.roll)*Math.min(1,dt*8)}
  else{b.pitch+=(-0.22-b.pitch)*dt*1.1;b.roll+=(b.steer*0.5-b.roll)*dt*3}
  /* progress */
  let best=1e12,bi=b.seg;for(let o=-6;o<=16;o++){const i=(b.seg+o+M)%M,d=(b.x-TX[i])**2+(b.z-TZ[i])**2;if(d<best){best=d;bi=i}}
  if(bi<M*0.25&&b.seg>M*0.75)b.lap++;else if(bi>M*0.75&&b.seg<M*0.25)b.lap--;
  b.seg=bi;b.prog=b.lap*M+bi;b.lat=(b.x-TX[bi])*RX[bi]+(b.z-TZ[bi])*RZ[bi];
  if(Math.abs(b.lat)>76){const s=Math.sign(b.lat);b.x=TX[bi]+RX[bi]*s*76;b.z=TZ[bi]+RZ[bi]*s*76}
  /* ramps: launch when the boat crosses a ramp lip on the water */
  if(state==='race'&&b.rampCool<=0&&b.flipT<=0&&sub>0&&Math.abs(b.lat)<14){const sp0=Math.hypot(b.vx,b.vz);
    if(sp0>12)for(const r of RAMPS){let dr=b.seg-r;if(dr>M/2)dr-=M;if(dr<-M/2)dr+=M;
      if(Math.abs(dr)<=0.6){b.vy+=6+sp0*0.16;b.rampCool=1.2;b.rampJump=true;b.jumpT=0;if(b.player){msg('RAMP!','#ffd83a',0.8);AU.beep(990,0.12,0.15)}break}}}
  /* spray + wake */
  const sp=Math.hypot(b.vx,b.vz);
  if(sub>0&&sp>3){
    b.spray+=sp*0.2*dt*60;
    while(b.spray>=1){b.spray-=1;const rx=(Math.random()-.5),k=Math.random();
      emit(b.x-sn*1.5+cs*rx*0.5,b.y+0.15,b.z-cs*1.5-sn*rx*0.5,b.vx*0.45+cs*rx*2.2,2.0+sp*0.24*(0.35+k),b.vz*0.45-sn*rx*2.2,0.45+Math.random()*0.6,0.16+Math.random()*0.3)}
    if(Math.random()<Math.abs(vl)*0.12+sp*0.012){const sd=vl>0?-1:1,side=Math.random()<0.75?sd:-sd;
      emit(b.x+sn*0.9+cs*side*0.5,b.y+0.1,b.z+cs*0.9-sn*side*0.5,b.vx*0.6+cs*side*(2+Math.abs(vl)),1.5+Math.random()*2.5,b.vz*0.6-sn*side*(2+Math.abs(vl)),0.4+Math.random()*0.3,0.14+Math.random()*0.24)}
    const wi=clamp(sp/22,0.15,1)*0.13;
    splat(b.x-sn*1.6,b.z-cs*1.6,1.05,wi);
    if(sp>10){splat(b.x-sn*0.2+cs*0.8,b.z-cs*0.2-sn*0.8,0.7,wi*0.4);splat(b.x-sn*0.2-cs*0.8,b.z-cs*0.2+sn*0.8,0.7,wi*0.4)}
  }
}
const shots=[],BALLOONS=[];const SHOT_V=38;
/* water balloons: thrown by collecting a pickup, burst on a boat or the water */
function throwBalloon(b){if(b.bcool>0||b.flipT>0)return;if(!b.player){if(b.balloons<=0)return;b.balloons--}b.bcool=0.7;
  const sn=Math.sin(b.th),cs=Math.cos(b.th);
  BALLOONS.push({x:b.x+sn*2,y:b.y+1.6,z:b.z+cs*2,vx:b.vx+sn*30,vy:6,vz:b.vz+cs*30,life:2.6,own:b})}
function stepBalloons(dt){
  if(state!=='race'){BALLOONS.length=0;return}
  for(let i=BALLOONS.length-1;i>=0;i--){const q=BALLOONS[i];
    q.vy-=9.81*dt;q.x+=q.vx*dt;q.y+=q.vy*dt;q.z+=q.vz*dt;q.life-=dt;
    let hit=null;for(const o of boats){if(o===q.own)continue;const dx=q.x-o.x,dz=q.z-o.z;if(dx*dx+dz*dz<9&&Math.abs(q.y-o.y-0.8)<2.2){hit=o;break}}
    if(hit||q.life<=0||q.y<waveH(q.x,q.z,T)){burst(q,hit);BALLOONS.splice(i,1)}}}
function burst(q,hit){
  const x=q.x,z=q.z,y=hit?hit.y+0.8:waveH(x,z,T);
  for(let k=0;k<70;k++){const a=Math.random()*6.283,sp=3+Math.random()*9;emit(x,y,z,Math.cos(a)*sp,3+Math.random()*8,Math.sin(a)*sp,0.7+Math.random()*0.6,0.3+Math.random()*0.5)}
  splat(x,z,4.5,0.9);AU.splash(0.9);
  for(const o of boats){if(o===q.own)continue;const dx=o.x-x,dz=o.z-z,d=Math.hypot(dx,dz);
    if(d>4.5)continue;
    const direct=o===hit;o.wet=Math.min(1,o.wet+(direct?0.7:0.4));
    const l=d||1;o.vx+=dx/l*2.5;o.vz+=dz/l*2.5;
    const pts=direct?POINTS.balloonDirect:POINTS.balloonSplash;award(q.own,pts);
    if(q.own.player)msg((direct?'DIRECT HIT +':'SPLASH +')+pts+' · '+TEAMS[o.i].name,direct?'#ff7fc0':'#5ff2ff',1.0)}}
/* ram: a fast boat closing on a rival flips it into the water */
function ramFlip(vic,str){vic.flipT=1.8;vic.flipDir=Math.random()<0.5?-1:1;vic.vy=Math.max(vic.vy,4.5);vic.wet=Math.min(1,vic.wet+0.6);
  landSplash(vic,0.9);AU.splash(0.8);
  award(str,POINTS.ram);if(str.player)msg('WIPEOUT! +'+POINTS.ram,'#ffd83a',1.2,true)
  if(vic.player)msg('WIPEOUT!','#ff5a4a',1.4,true)}
function findTarget(b,range,cone){let best=null,bd=range;for(const o of boats){if(o===b)continue;const dx=o.x-b.x,dz=o.z-b.z,d=Math.hypot(dx,dz);
    if(d<bd&&d>2.5&&Math.abs(wrapA(Math.atan2(dx,dz)-b.th))<cone){bd=d;best=o}}return best?{o:best,d:bd}:null}
function cannon(b,want,dt){
  if(b.tank<=0)b.lock=true;if(b.lock&&b.tank>0.3)b.lock=false;
  b.firing=want&&!b.lock;
  if(!b.firing){b.tank=Math.min(1,b.tank+0.22*dt);return}
  b.tank=Math.max(0,b.tank-0.42*dt);
  let dx=Math.sin(b.th),dz=Math.cos(b.th),lift=3.4;
  const tg=findTarget(b,b.player?52:34,b.player?0.26:0.3);
  if(tg){const t=tg.d/SHOT_V,ax=tg.o.x+(tg.o.vx-b.vx)*t-b.x,az=tg.o.z+(tg.o.vz-b.vz)*t-b.z,l=Math.hypot(ax,az)||1;dx=ax/l;dz=az/l;
    lift=clamp(4.9*t+(tg.o.y-b.y-0.3)/Math.max(t,0.1),1.5,8)}
  b.fireAcc+=dt*80;
  while(b.fireAcc>=1){b.fireAcc-=1;const sp=b.player?0.025:0.07,a=(Math.random()-.5)*2*sp,ca=Math.cos(a),sa=Math.sin(a),ex=dx*ca+dz*sa,ez=dz*ca-dx*sa,k=Math.random()*dt;
    const sx=b.x+Math.sin(b.th)*1.55,sz=b.z+Math.cos(b.th)*1.55,vx=b.vx+ex*SHOT_V,vz=b.vz+ez*SHOT_V,vy=lift+(Math.random()-.5)*0.6;
    if(shots.length<900)shots.push({x:sx+vx*k,y:b.y+0.75,z:sz+vz*k,vx,vy,vz,life:1.6,own:b})}}
function stepShots(dt){
  const pl=boats[0];
  for(let i=shots.length-1;i>=0;i--){const s=shots[i];s.vy-=9.81*dt;s.x+=s.vx*dt;s.y+=s.vy*dt;s.z+=s.vz*dt;s.life-=dt;let dead=s.life<=0;
    if(!dead)for(const o of boats){if(o===s.own)continue;const dx=s.x-o.x,dz=s.z-o.z;
      if(dx*dx+dz*dz<2.9&&Math.abs(s.y-o.y-0.6)<1.5){dead=true;const was=o.wet;o.wet=Math.min(1,o.wet+0.04);if(was<0.5&&o.wet>=0.5)award(s.own,POINTS.soak);
        const l=Math.hypot(s.vx,s.vz)||1;o.vx+=s.vx/l*0.10;o.vz+=s.vz/l*0.10;
        if(Math.random()<0.6)emit(s.x,s.y,s.z,o.vx+(Math.random()-.5)*7,1+Math.random()*4,o.vz+(Math.random()-.5)*7,0.35+Math.random()*0.3,0.3);
        if(state==='race'){if(o===pl&&was<0.45&&o.wet>=0.45){msg('SOAKED!','#ff5a4a',0.9);AU.splash(0.6)}
          if(s.own===pl&&was<0.5&&o.wet>=0.5){msg('DIRECT HIT +'+POINTS.soak+' · '+TEAMS[o.i].name,'#5ff2ff',0.9);AU.beep(990,0.1,0.15);AU.splash(0.3)}}
        break}}
    if(!dead&&s.y<waveH(s.x,s.z,T)){dead=true;if(Math.random()<0.35){emit(s.x,s.y+0.1,s.z,s.vx*0.1,1.5+Math.random()*2,s.vz*0.1,0.3,0.25);splat(s.x,s.z,0.6,0.12)}}
    if(dead){shots[i]=shots[shots.length-1];shots.pop()}}
  for(const b of boats)b.wet=Math.max(0,b.wet-0.42*dt)}
function simulate(dt){
  const racing=state==='race'||state==='done',frozen=!racing;
  const pl=boats[0];
  for(const b of boats){
    let inp;
    if(b.player&&state!=='done'&&state!=='title'&&!window.__auto)inp=playerInput();else inp=aiInput(b);
    let fire=false;if(state==='race'&&!b.fin&&b.flipT<=0){if(b.player&&!window.__auto)fire=!!inp.fire;else{const tg=findTarget(b,30,0.28);fire=!!tg&&(b.firing||b.tank>0.55)}}
    cannon(b,fire,dt);
    b.bcool=Math.max(0,b.bcool-dt);
    if(!b.player&&state==='race'&&!b.fin&&b.balloons>0&&b.bcool<=0){const tg=findTarget(b,38,0.25);if(tg&&Math.random()<dt*0.8)throwBalloon(b)}
    if(b.player)b.vmax=BASE_V+b.flow*FLOW_V;
    else{const gap=b.prog-pl.prog;b.vmax=BASE_V*b.skill*(gap>35?0.93:gap<-35?1.07:1)}
    if(b.fin&&!b.player)b.vmax=BASE_V*0.8;
    b.vmax*=1-0.38*b.wet;
    stepBoat(b,dt,inp,frozen);
  }
  stepShots(dt);stepBalloons(dt);
  for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){const a=boats[i],b=boats[j],dx=b.x-a.x,dz=b.z-a.z,d=Math.hypot(dx,dz);
    if(d<2.3&&d>0.01){const nx=dx/d,nz=dz/d,p=(2.3-d)*0.5;a.x-=nx*p;a.z-=nz*p;b.x+=nx*p;b.z+=nz*p;
      const rv=(b.vx-a.vx)*nx+(b.vz-a.vz)*nz;
      if(rv<-5&&state==='race'){if(Math.hypot(a.vx,a.vz)>=RAM_V&&b.flipT<=0)ramFlip(b,a);else if(Math.hypot(b.vx,b.vz)>=RAM_V&&a.flipT<=0)ramFlip(a,b)}
      if(rv<0){a.vx+=nx*rv*0.5;a.vz+=nz*rv*0.5;b.vx-=nx*rv*0.5;b.vz-=nz*rv*0.5}}}
  if(racing){raceT+=dt;for(const b of boats){if(!b.fin&&b.lap>=LAPS){b.fin=true;b.finT=raceT;finishOrder.push(b)}}}
  if(state==='race'){
    /* balloon pickups */
    for(const p of BALLOON_PICKS){if(p.t>0){p.t-=dt;continue}
      for(const b of boats){if(b.fin||b.balloons>=3)continue;const dx=b.x-p.x,dz=b.z-p.z;
        if(dx*dx+dz*dz<12){b.balloons++;p.t=12;if(b.player){msg('BALLOON!','#ff7fc0',0.8);AU.beep(1200,0.1,0.15)}break}}}
    /* buoys */
    const B=BUOYS[nb];
    if(pl.prog>=buoyLap*M+B.idx){
      const side=(pl.x-B.x)*RX[B.idx]+(pl.z-B.z)*RZ[B.idx];
      if(side*B.s>0){pl.flow=Math.min(5,pl.flow+1);msg(pl.flow===5?'MAX FLOW':'CLEAN PASS','#5ff2ff',0.9);AU.beep(880,0.12,0.18);setTimeout(()=>AU.beep(1320,0.18,0.18),90)}
      else{if(pl.flow>0)msg('MISSED — FLOW LOST','#ff5a4a',1.3);else msg('MISSED','#ff5a4a',0.9);pl.flow=0;AU.beep(160,0.35,0.22,'sawtooth')}
      nb++;if(nb>=NB){nb=0;buoyLap++}}
    /* laps */
    if(pl.lap!==pl._lap){
      if(pl.lap>=1&&pl.lap>(pl._lapMax||0)){lastLapT=raceT-lapStart;if(!bestLap||lastLapT<bestLap)bestLap=lastLapT;lapStart=raceT;pl._lapMax=pl.lap;
        if(pl.lap===LAPS-1)msg('FINAL LAP','#ffd83a',1.6);else if(pl.lap<LAPS)msg('LAP '+(pl.lap+1),'#fff',1.2);
        if(pl.lap<LAPS)AU.beep(660,0.25,0.15)}
      pl._lap=pl.lap}
    ampT=[1,1.15,1.3][clamp(pl.lap,0,2)];
    /* wrong way */
    const fwd=pl.vx*DX[pl.seg]+pl.vz*DZ[pl.seg];
    wrongT=fwd<-4?wrongT+dt:0;
    $('warn').textContent=wrongT>1?'WRONG WAY':Math.abs(pl.lat)>50?'OFF COURSE':'';
    if(pl.fin){state='done';resultsT=0;$('warn').textContent='';
      const place=finishOrder.indexOf(pl)+1;msg('FINISH!','#fff',2.2,true);AU.beep(523,0.2);setTimeout(()=>AU.beep(659,0.2),160);setTimeout(()=>AU.beep(784,0.5),320);
      let rec=false;try{if(!stored||pl.finT<stored.t){stored={t:pl.finT};localStorage.setItem('swellbreaker',JSON.stringify(stored));rec=true}}catch(e){}
      pl._place=place;pl._rec=rec}
  }
  AMP+=(ampT-AMP)*Math.min(1,dt*0.25);
}
function ranking(){return boats.slice().sort((a,b)=>(a.fin&&b.fin)?a.finT-b.finT:a.fin?-1:b.fin?1:b.prog-a.prog)}
function showResults(){
  const pl=boats[0],rk=ranking(),place=rk.indexOf(pl)+1;
  const tot=b=>(PLACE_PTS[rk.indexOf(b)]||0)+b.score;
  const board=rk.slice().sort((x,y)=>tot(y)-tot(x));
  const w=board[0],pp=PLACE_PTS[place-1]||0;
  $('resPos').innerHTML=place+'<span style="font-size:.45em">'+ORD[place-1]+'</span>';
  $('resHead').textContent=w===pl?'VICTORY':'WINNER: '+TEAMS[w.i].name;
  $('resTab').innerHTML='<tr class="hd"><td>POS</td><td>RACER</td><td>TIME</td><td>POINTS</td><td>TOTAL</td></tr>'+board.map(b=>`<tr class="${b.player?'me':''}${b===w?' win':''}"><td>${rk.indexOf(b)+1}</td><td>${TEAMS[b.i].name}</td><td>${b.fin?fmt(b.finT):'—'}</td><td>${b.score}</td><td>${tot(b)}</td></tr>`).join('');
  $('resBest').innerHTML='<b>WINNER: '+TEAMS[w.i].name+' · '+tot(w)+' pts</b><br>YOU: '+tot(pl)+' = placement '+pp+' + points '+pl.score+'<br>Best lap '+fmt(bestLap)+(stored?' · Record '+fmt(stored.t):'')+(pl._rec?' — new record!':'');
  $('results').classList.remove('hidden');$('hud').classList.add('hidden');$('msg').style.opacity=0}

/* ───────────────────────── HUD ───────────────────────── */
const mapC=$('map'),mctx=mapC.getContext('2d');
const mapBg=document.createElement('canvas');mapBg.width=mapBg.height=320;
const MS=320/860,mp=(x,z)=>[160-x*MS,160-z*MS];
(function(){const c=mapBg.getContext('2d');c.lineJoin='round';
  for(const[lw,st]of[[20,'rgba(0,25,50,.45)'],[13,'rgba(255,255,255,.85)'],[9,'rgba(20,110,170,.9)']]){c.beginPath();
    for(let i=0;i<=M;i++){const p=mp(TX[i%M],TZ[i%M]);i?c.lineTo(p[0],p[1]):c.moveTo(p[0],p[1])}c.lineWidth=lw;c.strokeStyle=st;c.stroke()}
  c.fillStyle='rgba(240,225,170,.9)';for(const I of ISL){if(Math.abs(I.x)+I.rs>420||Math.abs(I.z)+I.rs>420)continue;const p=mp(I.x,I.z);c.beginPath();c.arc(p[0],p[1],I.rs*MS,0,7);c.fill()}
  const a=mp(TX[0]+RX[0]*26,TZ[0]+RZ[0]*26),b=mp(TX[0]-RX[0]*26,TZ[0]-RZ[0]*26);c.strokeStyle='#fff';c.lineWidth=4;c.beginPath();c.moveTo(a[0],a[1]);c.lineTo(b[0],b[1]);c.stroke()})();
let hudAcc=0;
function drawHUD(dt){
  if(msgT>0){msgT-=dt;if(msgT<=0)$('msg').style.opacity=0}
  hudAcc+=dt;if(hudAcc<0.05)return;hudAcc=0;
  const pl=boats[0],rk=ranking(),place=rk.indexOf(pl)+1;
  $('posN').textContent=place;$('posS').textContent=ORD[place-1];
  $('lapN').textContent=clamp(pl.lap+1,1,LAPS);$('time').textContent=fmt(pl.fin?pl.finT:raceT);
  $('best').textContent=bestLap?'BEST LAP '+fmt(bestLap):'';
  $('spdN').textContent=Math.round(Math.hypot(pl.vx,pl.vz)*3.6);
  $('scN').textContent=pl.score;$('bal').textContent='🎈 UNLIMITED';
  const fl=$('flow').children;for(let i=0;i<5;i++)fl[i].classList.toggle('on',i<pl.flow);
  $('tankI').style.width=(pl.tank*100).toFixed(0)+'%';$('tank').classList.toggle('low',pl.lock);
  const B=BUOYS[nb],el=$('buoy');
  if(state==='race'||state==='count'){el.className=B.s>0?'r':'y';el.textContent=B.s>0?'RED · PASS RIGHT ▶':'◀ PASS LEFT · YELLOW'}else el.textContent='';
  mctx.clearRect(0,0,320,320);mctx.drawImage(mapBg,0,0);
  for(const b of BUOYS){const p=mp(b.x,b.z);mctx.fillStyle=b.s>0?'#ff4a3a':'#ffd83a';mctx.beginPath();mctx.arc(p[0],p[1],b===B?7:4,0,7);mctx.fill()}
  for(let i=3;i>=0;i--){const b=boats[i],p=mp(b.x,b.z);mctx.fillStyle=TEAMS[i].css;mctx.strokeStyle='#012';mctx.lineWidth=3;mctx.beginPath();mctx.arc(p[0],p[1],i?7:10,0,7);mctx.stroke();mctx.fill()}
}


/* ───────────────────────── render ───────────────────────── */
const cam={eye:[0,5,0],th:0,fov:1.1,ys:0};let camSnap=true,lastCd=4;
function resize(){
  const dpr=Math.min(window.devicePixelRatio||1,2)*quality;
  const w=Math.max(320,Math.round(canvas.clientWidth*dpr)),h=Math.max(200,Math.round(canvas.clientHeight*dpr));
  if(w===W&&h===Hh)return;W=w;Hh=h;engine.setSize(w,h);
}
function render(dt){
  resize();
  const pl=boats[0];
  /* camera: same chase rig as before, expressed as a Babylon FreeCamera */
  const sp=Math.hypot(pl.vx,pl.vz);
  let targetTh=pl.th,D=8.4,hgt=3.1;
  if(state==='title'){targetTh=pl.th+2.6+T*0.12;D=11;hgt=2.6}
  else if(state==='done'){targetTh=pl.th+Math.PI*0.8+resultsT*0.25;D=10;hgt=2.8}
  if(camSnap){cam.th=targetTh;cam.ys=pl.y;camSnap=false}
  cam.th+=wrapA(targetTh-cam.th)*Math.min(1,dt*(state==='race'||state==='count'?4.5:2));
  cam.ys+=(pl.y-cam.ys)*Math.min(1,dt*5);
  const cs=Math.sin(cam.th),cc=Math.cos(cam.th);
  const ex=pl.x-cs*D,ez=pl.z-cc*D,ey=Math.max(cam.ys+hgt,waveH(ex,ez,T)+1.1);
  cam.eye=[ex,ey,ez];
  const tfov=(60+17*Math.pow(clamp(sp/36,0,1),2))*Math.PI/180;cam.fov+=(tfov-cam.fov)*Math.min(1,dt*3);
  const roll=state==='race'?-pl.steer*0.05*clamp(sp/20,0,1):0;
  const rightV=[-cc,0,cs];
  const up=V3.norm([rightV[0]*roll,1,rightV[2]*roll]);
  camera.fov=cam.fov;camera.position.set(ex,ey,ez);camera.upVector.set(up[0],up[1],up[2]);
  camera.setTarget(new BJS.Vector3(pl.x+cs*5,cam.ys+1.3,pl.z+cc*5));

  updateFoam(dt);
  SKY_MAT.setFloat('uT',T);
  OCEAN_MAT.setFloat('uT',T);OCEAN_MAT.setFloat('uAmp',AMP);
  const isl=new Float32Array(32);ISL.forEach((I,i)=>{isl[i*4]=I.x;isl[i*4+1]=I.z;isl[i*4+2]=I.rs});
  for(let i=ISL.length;i<8;i++){isl[i*4]=1e6;isl[i*4+2]=1}
  OCEAN_MAT.setArray4('uIsl',isl);
  const bd=new Float32Array(16);boats.forEach((b,i)=>{bd[i*4]=b.x;bd[i*4+1]=b.z;bd[i*4+2]=b.th;bd[i*4+3]=Math.max(0,b.y-waveH(b.x,b.z,T))});
  OCEAN_MAT.setArray4('uBoat',bd);

  /* boats: rider follows the hull and leans with steering */
  for(const b of boats){
    const m=M4.chain(M4.tr(b.x,b.y,b.z),M4.ry(b.th),M4.rx(-b.pitch),M4.rz(b.roll));
    place(NODE.ski[b.i],m);
    place(NODE.rider[b.i],M4.chain(m,M4.tr(0,0.64,-0.35),M4.rz(b.steer*0.32),M4.rx(b.air>0.15?-0.25:0)))}
  /* balloons: pickups bob on the water, thrown ones fly */
  let nbal=0;
  for(const p of BALLOON_PICKS){if(p.t>0)continue;const node=balNode(nbal++);node.setEnabled(true);
    place(node,M4.tr(p.x,waveH(p.x,p.z,T)+3.2+Math.sin(T*3+p.x)*0.4,p.z))}
  for(const q of BALLOONS){const node=balNode(nbal++);node.setEnabled(true);place(node,M4.tr(q.x,q.y,q.z))}
  for(let i=nbal;i<NODE.bal.length;i++)NODE.bal[i].setEnabled(false);
  /* buoys and the chevron that points at the next one */
  const B=BUOYS[nb];
  BUOYS.forEach((b,i)=>{const y=waveH(b.x,b.z,T),g=waveG(b.x,b.z,T);
    place(NODE.buoy[i],M4.chain(M4.tr(b.x,y-0.1,b.z),M4.rx(g[1]*0.7),M4.rz(-g[0]*0.7),M4.sc(1.25)))});
  ARROW.r.setEnabled(false);ARROW.y.setEnabled(false);
  if(state!=='title'&&state!=='done'){
    const y=waveH(B.x,B.z,T),wx=RX[B.idx]*B.s,wz=RZ[B.idx]*B.s,arr=B.s>0?ARROW.r:ARROW.y;
    arr.setEnabled(true);place(arr,M4.chain(M4.tr(B.x+wx*5,y+5.2+Math.sin(T*4)*0.35,B.z+wz*5),M4.ry(Math.atan2(-wz,wx)),M4.sc(1.5)))}
  FLOATS.forEach((f,i)=>{const node=NODE.floats[i],dx=f[0]-cam.eye[0],dz=f[1]-cam.eye[2],near=dx*dx+dz*dz<=500*500;
    node.setEnabled(near);if(near)place(node,M4.tr(f[0],waveH(f[0],f[1],T),f[1]))});

  placeSpectators();
  const n=stepParticles(dt);PART_MESH.setEnabled(n>0);
  PART_MAT.setFloat('uPS',Hh/(2*Math.tan(cam.fov/2)));
  const boost=state==='race'?clamp((sp-26)/9,0,1):0;
  PIPE.chromaticAberration.aberrationAmount=6+20*boost;
  scene.render();
}
/* ───────────────────────── main loop ───────────────────────── */
let last=0,acc=0,frames=0,slowT=0,alive=0;
resetRace();
function frame(now){
  requestAnimationFrame(frame);
  let dt=Math.min(0.05,(now-last)/1000||0.016);last=now;alive+=dt;
  /* adaptive resolution */
  if(alive>3){slowT=slowT*0.95+dt*0.05;frames++;if(frames>90&&slowT>0.026&&quality>0.5){quality-=0.17;frames=0;slowT=0.016}}
  if(state==='count'){cd-=dt;const c=Math.ceil(cd);
    if(c!==lastCd&&c>0&&c<=3){msg(String(c),'#fff',0.8,true);AU.beep(440,0.18,0.2);lastCd=c}
    if(cd<=0){state='race';msg('GO!','#5ff2ff',1,true);AU.beep(880,0.5,0.22)}}
  if(state==='done'){const was=resultsT;resultsT+=dt;if(was<2.6&&resultsT>=2.6)showResults();else if(resultsT>2.6&&Math.floor(was*2)!==Math.floor(resultsT*2))showResults()}
  acc+=dt;const h=1/120;let steps=0;
  while(acc>=h&&steps<8){simulate(h);T+=h;acc-=h;steps++}
  if(steps===8)acc=0;
  const pl=boats[0];
  if(state==='race'||state==='count')AU.update(Math.hypot(pl.vx,pl.vz),pl.thr,pl.air>0.1,pl.firing);else AU.idle();
  render(dt);
  if(state!=='title')drawHUD(dt);
}
window.__dbg=()=>({state,boats,T,AMP,raceT,go(){state='race'},ff(n){for(let i=0;i<n;i++){simulate(1/120);T+=1/120}}});
requestAnimationFrame(frame);
