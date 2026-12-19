/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace MetaMathlibExt
namespace PersiflageSpiders
open Polynomial Matrix
noncomputable section
public def deg : Fin 3 → ℕ := ![14,19,21]
public def legA : Fin 3 → ℕ := ![3,2,2]
public def legB : Fin 3 → ℕ := ![3,8,7]
public def legC : Fin 3 → ℕ := ![7,8,11]
public abbrev I (k : Fin 3) := Fin (deg k)
public def parent (k : Fin 3) (v : I k) : ℕ := if v.val+1=legA k ∨ v.val+1=legA k+legB k ∨
  v.val+2=deg k then deg k-1 else v.val+1
public def adj (k : Fin 3) : Matrix (I k) (I k) ℚ := fun i j =>
  if (i.val<deg k-1 ∧ parent k i=j.val) ∨ (j.val<deg k-1 ∧ parent k j=i.val) then 1 else 0
public def cubic {A : Type*} [CommRing A] (y : A) := y^3-8*y^2+17*y-5
public def commonP {A : Type*} [CommRing A] (y : A) := (y-1)*(y-2)*cubic y
public def rest {A : Type*} [CommRing A] (k : Fin 3) (y : A) := (![y-2,y^4-7*y^3+15*y^2-10*y+1,
  y^5-9*y^4+28*y^3-35*y^2+15*y-1]:Fin 3 → A) k
public def e (k : Fin 3) : ℕ := if k=0 then 2 else 1
public def rhs {A : Type*} [CommRing A] (k : Fin 3) (x : A) := x^(e k)*commonP (x^2)*rest k (x^2)
private def piv0_0 : Array ℚ := #[5,24/5,115/24,5,24/5,115/24,5,24/5,115/24,551/115,2640/551,
    12649/2640,60605/12649,
    53016/12121]
private def piv0_1 : Array ℚ := #[6,35/6,204/35,6,35/6,204/35,6,35/6,204/35,1189/204,
    6930/1189,40391/6930,235416/40391,
    1291325/235416]
private def piv0_2 : Array ℚ := #[7,48/7,329/48,7,48/7,329/48,7,48/7,329/48,2255/329,
    15456/2255,105937/15456,
    726103/105937,4764912/726103]
private def piv0_3 : Array ℚ := #[8,63/8,496/63,8,63/8,496/63,8,63/8,496/63,3905/496,
    30744/3905,242047/30744,
    1905632/242047,14518917/1905632]
private def piv0_4 : Array ℚ := #[9,80/9,711/80,9,80/9,711/80,9,80/9,711/80,6319/711,
    56160/6319,499121/56160,
    4435929/499121,38426000/4435929]
private def piv0_5 : Array ℚ := #[10,99/10,980/99,10,99/10,980/99,10,99/10,980/99,9701/980,
    96030/9701,950599/96030,
    9409960/950599,18249561/1881992]
private def piv0_6 : Array ℚ := #[11,120/11,1309/120,11,120/11,1309/120,11,120/11,1309/120,
    14279/1309,155760/14279,
    1699081/155760,18534131/1699081,198778200/18534131]
private def piv0_7 : Array ℚ := #[12,143/12,1704/143,12,143/12,1704/143,12,143/12,1704/143,
    20305/1704,241956/20305,
    2883167/241956,34356048/2883167,403623077/34356048]
private def piv0_8 : Array ℚ := #[13,168/13,2171/168,13,168/13,2171/168,13,168/13,2171/168,
    28055/2171,362544/28055,
    4685017/362544,60542677/4685017,772999752/60542677]
private def piv0_9 : Array ℚ := #[14,195/14,2716/195,14,195/14,2716/195,14,195/14,2716/195,
    37829/2716,526890/37829,
    7338631/526890,102213944/7338631,1408979325/102213944]
private def piv0_10 : Array ℚ := #[15,224/15,3345/224,15,224/15,3345/224,15,224/15,3345/224,
    49951/3345,745920/49951,
    11138849/745920,166336815/11138849,492327136/33267363]
private def piv0_11 : Array ℚ := #[16,255/16,4064/255,16,255/16,4064/255,16,255/16,4064/255,
    64769/4064,1032240/64769,
    16451071/1032240,262184896/16451071,4145605125/262184896]
private def piv0_12 : Array ℚ := #[17,288/17,4879/288,17,288/17,4879/288,17,288/17,4879/288,
    82655/4879,1400256/82655,
    23721697/1400256,401868593/23721697,6760600992/401868593]
private def piv0_13 : Array ℚ := #[18,323/18,5796/323,18,323/18,5796/323,18,323/18,5796/323,
    104005/5796,1866294/104005,
    33489287/1866294,600940872/33489287,10716467837/600940872]
private def piv0_14 : Array ℚ := #[19,360/19,6821/360,19,360/19,6821/360,19,360/19,6821/360,
    129239/6821,2448720/129239,
    46396441/2448720,879083659/46396441,16563400200/879083659]
private def piv0_15 : Array ℚ := #[20,399/20,7960/399,20,399/20,7960/399,20,399/20,7960/399,
    158801/7960,3168060/158801,
    63202399/3168060,1260879920/63202399,5005598241/252175984]
private def piv0_16 : Array ℚ := #[21,440/21,9219/440,21,440/21,9219/440,21,440/21,9219/440,
    193159/9219,4047120/193159,
    84796361/4047120,1776676461/84796361,37055816600/1776676461]
private def piv0_17 : Array ℚ := #[22,483/22,10604/483,22,483/22,10604/483,22,483/22,
    10604/483,232805/10604,
    5111106/232805,112211527/5111106,2463542488/112211527,53861300157/2463542488]
private def piv0_18 : Array ℚ := #[23,528/23,12121/528,23,528/23,12121/528,23,528/23,
    12121/528,278255/12121,
    6387744/278255,146639857/6387744,3366328967/146639857,76985646672/3366328967]
private def piv0_19 : Array ℚ := #[24,575/24,13776/575,24,575/24,13776/575,24,575/24,
    13776/575,330049/13776,
    7907400/330049,189447551/7907400,4538833824/189447551,108363669125/4538833824]
private def piv0_20 : Array ℚ := #[25,624/25,15575/624,25,624/25,15575/624,25,624/25,
    15575/624,388751/15575,
    9703200/388751,242191249/9703200,6045078025/242191249,30080075376/1209015605]
private def piv0_21 : Array ℚ := #[26,675/26,17524/675,26,675/26,17524/675,26,675/26,
    17524/675,454949/17524,
    11811150/454949,306634951/11811150,7960697576/306634951,206058232125/7960697576]
private def piv0 (t : Fin 22) (n : ℕ) : ℚ := ((#[piv0_0,piv0_1,piv0_2,piv0_3,piv0_4,piv0_5,piv0_6,
    piv0_7,piv0_8,piv0_9,piv0_10,piv0_11,
    piv0_12,piv0_13,piv0_14,piv0_15,piv0_16,piv0_17,piv0_18,piv0_19,piv0_20,piv0_21]:Array
      (Array ℚ))[t.val]!).getD n 0
private def piv1_0 : Array ℚ := #[5,24/5,5,24/5,115/24,551/115,2640/551,12649/2640,
    60605/12649,290376/60605,5,24/5,
    115/24,551/115,2640/551,12649/2640,60605/12649,290376/60605,1270175/290376]
private def piv1_1 : Array ℚ := #[6,35/6,6,35/6,204/35,1189/204,6930/1189,40391/6930,
    235416/40391,1372105/235416,6,35/6,
    204/35,1189/204,6930/1189,40391/6930,235416/40391,1372105/235416,1505316/274421]
private def piv1_2 : Array ℚ := #[7,48/7,7,48/7,329/48,2255/329,15456/2255,105937/15456,
    726103/105937,4976784/726103,7,
    48/7,329/48,2255/329,15456/2255,105937/15456,726103/105937,4976784/726103,
    32659501/4976784]
private def piv1_3 : Array ℚ := #[8,63/8,8,63/8,496/63,3905/496,30744/3905,242047/30744,
    1905632/242047,15003009/1905632,
    8,63/8,496/63,3905/496,30744/3905,242047/30744,1905632/242047,15003009/1905632,
    114307664/15003009]
private def piv1_4 : Array ℚ := #[9,80/9,9,80/9,711/80,6319/711,56160/6319,499121/56160,
    4435929/499121,39424240/4435929,
    9,80/9,711/80,6319/711,56160/6319,499121/56160,4435929/499121,39424240/4435929,
    68302215/7884848]
private def piv1_5 : Array ℚ := #[10,99/10,10,99/10,980/99,9701/980,96030/9701,950599/96030,
    9409960/950599,
    93149001/9409960,10,99/10,980/99,9701/980,96030/9701,950599/96030,9409960/950599,
    93149001/9409960,903261100/93149001]
private def piv1_6 : Array ℚ := #[11,120/11,11,120/11,1309/120,14279/1309,155760/14279,
    1699081/155760,18534131/1699081,
    202176360/18534131,11,120/11,1309/120,14279/1309,155760/14279,1699081/155760,
    18534131/1699081,202176360/18534131,433667773/40435272]
private def piv1_7 : Array ℚ := #[12,143/12,12,143/12,1704/143,20305/1704,241956/20305,
    2883167/241956,34356048/2883167,
    409389409/34356048,12,143/12,1704/143,20305/1704,241956/20305,2883167/241956,
    34356048/2883167,409389409/34356048,4809606456/409389409]
private def piv1_8 : Array ℚ := #[13,168/13,13,168/13,2171/168,28055/2171,362544/28055,
    4685017/362544,60542677/4685017,
    782369784/60542677,13,168/13,2171/168,28055/2171,362544/28055,4685017/362544,
    60542677/4685017,782369784/60542677,9989181319/782369784]
private def piv1_9 : Array ℚ := #[14,195/14,14,195/14,2716/195,37829/2716,526890/37829,
    7338631/526890,102213944/7338631,
    1423656585/102213944,14,195/14,2716/195,37829/2716,526890/37829,7338631/526890,
    102213944/7338631,1423656585/102213944,3924910612/284731317]
private def piv1_10 : Array ℚ := #[15,224/15,15,224/15,3345/224,49951/3345,745920/49951,
    11138849/745920,
    166336815/11138849,2483913376/166336815,15,224/15,3345/224,49951/3345,745920/49951,
    11138849/745920,166336815/11138849,2483913376/166336815,36759693525/2483913376]
private def piv1_11 : Array ℚ := #[16,255/16,16,255/16,4064/255,64769/4064,1032240/64769,
    16451071/1032240,
    262184896/16451071,4178507265/262184896,16,255/16,4064/255,64769/4064,1032240/64769,
    16451071/1032240,262184896/16451071,4178507265/262184896,13213913120/835701453]
private def piv1_12 : Array ℚ := #[17,288/17,17,288/17,4879/288,82655/4879,1400256/82655,
    23721697/1400256,
    401868593/23721697,6808044384/401868593,17,288/17,4879/288,82655/4879,1400256/82655,
    23721697/1400256,401868593/23721697,6808044384/401868593,114531153611/6808044384]
private def piv1_13 : Array ℚ := #[18,323/18,18,323/18,5796/323,104005/5796,1866294/104005,
    33489287/1866294,
    600940872/33489287,10783446409/600940872,18,323/18,5796/323,104005/5796,
    1866294/104005,33489287/1866294,600940872/33489287,10783446409/600940872,
    192299218524/10783446409]
private def piv1_14 : Array ℚ := #[19,360/19,19,360/19,6821/360,129239/6821,2448720/129239,
    46396441/2448720,
    879083659/46396441,16656193080/879083659,19,360/19,6821/360,129239/6821,
    2448720/129239,46396441/2448720,879083659/46396441,16656193080/879083659,
    62766084869/3331238616]
private def piv1_15 : Array ℚ := #[20,399/20,20,399/20,7960/399,158801/7960,3168060/158801,
    63202399/3168060,
    1260879920/63202399,25154396001/1260879920,20,399/20,7960/399,158801/7960,
    3168060/158801,63202399/3168060,1260879920/63202399,25154396001/1260879920,
    499305288200/25154396001]
private def piv1_16 : Array ℚ := #[21,440/21,21,440/21,9219/440,193159/9219,4047120/193159,
    84796361/4047120,
    1776676461/84796361,37225409320/1776676461,21,440/21,9219/440,193159/9219,
    4047120/193159,84796361/4047120,1776676461/84796361,37225409320/1776676461,
    155280715107/7445081864]
private def piv1_17 : Array ℚ := #[22,483/22,22,483/22,10604/483,232805/10604,5111106/232805,
    112211527/5111106,
    2463542488/112211527,54085723209/2463542488,22,483/22,10604/483,232805/10604,
    5111106/232805,112211527/5111106,2463542488/112211527,54085723209/2463542488,
    1182495293716/54085723209]
private def piv1_18 : Array ℚ := #[23,528/23,23,528/23,12121/528,278255/12121,6387744/278255,
    146639857/6387744,
    3366328967/146639857,77278926384/3366328967,23,528/23,12121/528,278255/12121,
    6387744/278255,146639857/6387744,3366328967/146639857,77278926384/3366328967,
    1767316332029/77278926384]
private def piv1_19 : Array ℚ := #[24,575/24,24,575/24,13776/575,330049/13776,7907400/330049,
    189447551/7907400,
    4538833824/189447551,108742564225/4538833824,24,575/24,13776/575,330049/13776,
    7907400/330049,189447551/7907400,4538833824/189447551,108742564225/4538833824,
    519241010736/21748512845]
private def piv1_20 : Array ℚ := #[25,624/25,25,624/25,15575/624,388751/15575,9703200/388751,
    242191249/9703200,
    6045078025/242191249,150884759376/6045078025,25,624/25,15575/624,388751/15575,
    9703200/388751,242191249/9703200,6045078025/242191249,150884759376/6045078025,
    3753983765875/150884759376]
private def piv1_21 : Array ℚ := #[26,675/26,26,675/26,17524/675,454949/17524,11811150/454949,
    306634951/11811150,
    7960697576/306634951,206671502025/7960697576,26,675/26,17524/675,454949/17524,
    11811150/454949,306634951/11811150,7960697576/306634951,206671502025/7960697576,
    1069915395484/41334300405]
private def piv1 (t : Fin 22) (n : ℕ) : ℚ := ((#[piv1_0,piv1_1,piv1_2,piv1_3,piv1_4,piv1_5,piv1_6,
    piv1_7,piv1_8,piv1_9,piv1_10,piv1_11,
    piv1_12,piv1_13,piv1_14,piv1_15,piv1_16,piv1_17,piv1_18,piv1_19,piv1_20,piv1_21]:Array
      (Array ℚ))[t.val]!).getD n 0
private def piv2_0 : Array ℚ := #[5,24/5,5,24/5,115/24,551/115,2640/551,12649/2640,
    60605/12649,5,24/5,115/24,551/115,
    2640/551,12649/2640,60605/12649,290376/60605,1391275/290376,6665999/1391275,
    31938720/6665999,14725191791/3366341088]
private def piv2_1 : Array ℚ := #[6,35/6,6,35/6,204/35,1189/204,6930/1189,40391/6930,
    235416/40391,6,35/6,204/35,
    1189/204,6930/1189,40391/6930,235416/40391,1372105/235416,7997214/1372105,
    46611179/7997214,271669860/46611179,343943889841/62701403688]
private def piv2_2 : Array ℚ := #[7,48/7,7,48/7,329/48,2255/329,15456/2255,105937/15456,
    726103/105937,7,48/7,329/48,
    2255/329,15456/2255,105937/15456,726103/105937,4976784/726103,34111385/4976784,
    233802911/34111385,1602508992/233802911,23209381172059/3536737345344]
private def piv2_3 : Array ℚ := #[8,63/8,8,63/8,496/63,3905/496,30744/3905,242047/30744,
    1905632/242047,8,63/8,496/63,
    3905/496,30744/3905,242047/30744,1905632/242047,15003009/1905632,118118440/15003009,
    929944511/118118440,7321437648/929944511,214314082060549/28128963443616]
private def piv2_4 : Array ℚ := #[9,80/9,9,80/9,711/80,6319/711,56160/6319,499121/56160,
    4435929/499121,9,80/9,711/80,
    6319/711,56160/6319,499121/56160,4435929/499121,39424240/4435929,350382231/39424240,
    3114015839/350382231,27675760320/3114015839,299147931573535/34533813727296]
private def piv2_5 : Array ℚ := #[10,99/10,10,99/10,980/99,9701/980,96030/9701,950599/96030,
    9409960/950599,10,99/10,
    980/99,9701/980,96030/9701,950599/96030,9409960/950599,93149001/9409960,
    922080050/93149001,9127651499/922080050,90354434940/9127651499,
    1682582149674161/173516656858776]
private def piv2_6 : Array ℚ := #[11,120/11,11,120/11,1309/120,14279/1309,155760/14279,
    1699081/155760,18534131/1699081,
    11,120/11,1309/120,14279/1309,155760/14279,1699081/155760,18534131/1699081,
    202176360/18534131,2205405829/202176360,24057287759/2205405829,
    262424759520/24057287759,7970107262693423/743134434008736]
private def piv2_7 : Array ℚ := #[12,143/12,12,143/12,1704/143,20305/1704,241956/20305,
    2883167/241956,34356048/2883167,
    12,143/12,1704/143,20305/1704,241956/20305,2883167/241956,34356048/2883167,
    409389409/34356048,4878316860/409389409,58130412911/4878316860,
    692686638072/58130412911,164075357527401029/13965947996807664]
private def piv2_8 : Array ℚ := #[13,168/13,13,168/13,2171/168,28055/2171,362544/28055,
    4685017/362544,60542677/4685017,
    13,168/13,2171/168,28055/2171,362544/28055,4685017/362544,60542677/4685017,
    782369784/60542677,10110264515/782369784,130651068911/10110264515,
    1688353631328/130651068911,601150261111535179/47083117716843936]
private def piv2_9 : Array ℚ := #[14,195/14,14,195/14,2716/195,37829/2716,526890/37829,
    7338631/526890,102213944/7338631,
    14,195/14,2716/195,37829/2716,526890/37829,7338631/526890,102213944/7338631,
    1423656585/102213944,19828978246/1423656585,276182038859/19828978246,
    3846719565780/276182038859,399112597629412913/28953488827712904]
private def piv2_10 : Array ℚ := #[15,224/15,15,224/15,3345/224,49951/3345,745920/49951,
    11138849/745920,
    166336815/11138849,15,224/15,3345/224,49951/3345,745920/49951,11138849/745920,
    166336815/11138849,2483913376/166336815,37092363825/2483913376,
    553901543999/37092363825,8271430796160/553901543999,
    1217414110638418111/82262687840129664]
private def piv2_11 : Array ℚ := #[16,255/16,16,255/16,4064/255,64769/4064,1032240/64769,
    16451071/1032240,
    262184896/16451071,16,255/16,4064/255,64769/4064,1032240/64769,16451071/1032240,
    262184896/16451071,4178507265/262184896,66593931344/4178507265,
    1061324394239/66593931344,16914596376480/1061324394239,
    3450848508270367745/218245654126446144]
private def piv2_12 : Array ℚ := #[17,288/17,17,288/17,4879/288,82655/4879,1400256/82655,
    23721697/1400256,
    401868593/23721697,17,288/17,4879/288,82655/4879,1400256/82655,23721697/1400256,
    401868593/23721697,6808044384/401868593,115334885935/6808044384,
    1953885016511/115334885935,33100710394752/1953885016511,
    45866100628049315899/2726406213084537984]
private def piv2_13 : Array ℚ := #[18,323/18,18,323/18,5796/323,104005/5796,1866294/104005,
    33489287/1866294,
    600940872/33489287,18,323/18,5796/323,104005/5796,1866294/104005,33489287/1866294,
    600940872/33489287,10783446409/600940872,193501094490/10783446409,
    3472236254411/193501094490,62306751484908/3472236254411,
    115201573197711550709/6460088607458231256]
private def piv2_14 : Array ℚ := #[19,360/19,19,360/19,6821/360,129239/6821,2448720/129239,
    46396441/2448720,
    879083659/46396441,19,360/19,6821/360,129239/6821,2448720/129239,46396441/2448720,
    879083659/46396441,16656193080/879083659,315588584861/16656193080,
    5979526919279/315588584861,113295422881440/5979526919279,
    55022942983717318031/2920280161107421152]
private def piv2_15 : Array ℚ := #[20,399/20,20,399/20,7960/399,158801/7960,3168060/158801,
    63202399/3168060,
    1260879920/63202399,20,399/20,7960/399,158801/7960,3168060/158801,63202399/3168060,
    1260879920/63202399,25154396001/1260879920,501827040100/25154396001,
    10011386405999/501827040100,199725901079880/10011386405999,
    125596436550977208641/6327396436571030352]
private def piv2_16 : Array ℚ := #[21,440/21,21,440/21,9219/440,193159/9219,4047120/193159,
    84796361/4047120,
    1776676461/84796361,21,440/21,9219/440,193159/9219,4047120/193159,84796361/4047120,
    1776676461/84796361,37225409320/1776676461,779956919259/37225409320,
    16341869895119/779956919259,342399310878240/16341869895119,
    275255151697541317807/13197370558628706912]
private def piv2_17 : Array ℚ := #[22,483/22,22,483/22,10604/483,232805/10604,5111106/232805,
    112211527/5111106,
    2463542488/112211527,22,483/22,10604/483,232805/10604,5111106/232805,
    112211527/5111106,2463542488/112211527,54085723209/2463542488,
    1187422368110/54085723209,26069206375211/1187422368110,572335117886532/26069206375211,
    2907083539192583095669/132966039257634887304]
private def piv2_18 : Array ℚ := #[23,528/23,23,528/23,12121/528,278255/12121,6387744/278255,
    146639857/6387744,
    3366328967/146639857,23,528/23,12121/528,278255/12121,6387744/278255,
    146639857/6387744,3366328967/146639857,77278926384/3366328967,
    1774048977865/77278926384,40725847564511/1774048977865,934920445005888/40725847564511,
    5938078998142377978139/259652650430150256576]
private def piv2_19 : Array ℚ := #[24,575/24,24,575/24,13776/575,330049/13776,7907400/330049,
    189447551/7907400,
    4538833824/189447551,24,575/24,13776/575,330049/13776,7907400/330049,
    189447551/7907400,4538833824/189447551,108742564225/4538833824,
    2605282707576/108742564225,62418042417599/2605282707576,
    1495427735314800/62418042417599,2352642815989882821889/98540911533021683040]
private def piv2_20 : Array ℚ := #[25,624/25,25,624/25,15575/624,388751/15575,9703200/388751,
    242191249/9703200,
    6045078025/242191249,25,624/25,15575/624,388751/15575,9703200/388751,
    242191249/9703200,6045078025/242191249,150884759376/6045078025,
    3766073906375/150884759376,94000962899999/3766073906375,
    2346257998593600/94000962899999,4531339822834213894751/182129215644027637440]
private def piv2_21 : Array ℚ := #[26,675/26,26,675/26,17524/675,454949/17524,11811150/454949,
    306634951/11811150,
    7960697576/306634951,26,675/26,17524/675,454949/17524,11811150/454949,
    306634951/11811150,7960697576/306634951,206671502025/7960697576,
    5365498355074/206671502025,139296285729899/5365498355074,
    3616337930622300/139296285729899,8504635964172400946609/328561659419102942040]
private def piv2 (t : Fin 22) (n : ℕ) : ℚ := ((#[piv2_0,piv2_1,piv2_2,piv2_3,piv2_4,piv2_5,piv2_6,
    piv2_7,piv2_8,piv2_9,piv2_10,piv2_11,
    piv2_12,piv2_13,piv2_14,piv2_15,piv2_16,piv2_17,piv2_18,piv2_19,piv2_20,piv2_21]:Array
      (Array ℚ))[t.val]!).getD n 0
private def pivot (k : Fin 3) := (![piv0,piv1,piv2]:Fin 3 → Fin 22 → ℕ → ℚ) k
private def atX (t : Fin 22) : ℚ := 5+t.val
private def lo (k : Fin 3) (t : Fin 22) : Matrix (I k) (I k) ℚ := fun i j =>
  if i=j then 1 else if j.val<deg k-1 ∧ parent k j=i.val then -1/pivot k t j.val else 0
private def up (k : Fin 3) (t : Fin 22) : Matrix (I k) (I k) ℚ := fun i j =>
  if i=j then pivot k t i.val else if i.val<deg k-1 ∧ parent k i=j.val then -1 else 0
private def b (k : Fin 3) (t : Fin 22) : Matrix (I k) (I k) ℚ := (Matrix.scalar (I k)) (atX t)-adj k
private lemma eB (k : Fin 3) (t : Fin 22) (i j : I k) : b k t i j=(if i=j then atX t else 0)-adj k
    i j := by
  simp [b,Matrix.scalar_apply,Matrix.diagonal_apply]
private def children (k : Fin 3) (i : I k) := Finset.univ.filter fun j:I k => j.val<deg k-1 ∧
    parent k j=i.val
private lemma larger (k : Fin 3) (v : I k) : v.val<parent k v ∨ v.val=deg k-1 := by
  exact (by decide +kernel : ∀ (k:Fin 3) (v:I k),v.val<parent k v ∨ v.val=deg k-1) k v
private lemma low (k : Fin 3) (t : Fin 22) : (lo k t).IsLowerTriangular := by
  intro i j hij; change i.val < j.val at hij
  have hp:=larger k j; rw [lo,ite_eq_right (by intro e; subst j; omega)]
  rw [ite_eq_right (by omega)]
private lemma high (k : Fin 3) (t : Fin 22) : (up k t).IsUpperTriangular := by
  intro i j hij; change j.val < i.val at hij
  have hp:=larger k i; rw [up,ite_eq_right (by intro e; subst j; omega)]
  rw [ite_eq_right (by omega)]
private lemma cert0 : ∀ (i j:I 0),(if i=j then atX 0 else 0)-adj 0 i j=
    ∑ v:I 0,lo 0 0 i v*up 0 0 v j := by decide +kernel
private lemma cert1 : ∀ (i j:I 0),(if i=j then atX 1 else 0)-adj 0 i j=
    ∑ v:I 0,lo 0 1 i v*up 0 1 v j := by decide +kernel
private lemma cert2 : ∀ (i j:I 0),(if i=j then atX 2 else 0)-adj 0 i j=
    ∑ v:I 0,lo 0 2 i v*up 0 2 v j := by decide +kernel
private lemma cert3 : ∀ (i j:I 0),(if i=j then atX 3 else 0)-adj 0 i j=
    ∑ v:I 0,lo 0 3 i v*up 0 3 v j := by decide +kernel
private lemma cert4 : ∀ (i j:I 0),(if i=j then atX 4 else 0)-adj 0 i j=
    ∑ v:I 0,lo 0 4 i v*up 0 4 v j := by decide +kernel
private lemma cert5 : ∀ (i j:I 0),(if i=j then atX 5 else 0)-adj 0 i j=
    ∑ v:I 0,lo 0 5 i v*up 0 5 v j := by decide +kernel
private lemma cert6 : ∀ (i j:I 0),(if i=j then atX 6 else 0)-adj 0 i j=
    ∑ v:I 0,lo 0 6 i v*up 0 6 v j := by decide +kernel
private lemma cert7 : ∀ (i j:I 0),(if i=j then atX 7 else 0)-adj 0 i j=
    ∑ v:I 0,lo 0 7 i v*up 0 7 v j := by decide +kernel
private lemma cert8 : ∀ (i j:I 0),(if i=j then atX 8 else 0)-adj 0 i j=
    ∑ v:I 0,lo 0 8 i v*up 0 8 v j := by decide +kernel
private lemma cert9 : ∀ (i j:I 0),(if i=j then atX 9 else 0)-adj 0 i j=
    ∑ v:I 0,lo 0 9 i v*up 0 9 v j := by decide +kernel
private lemma cert10 : ∀ (i j:I 0),(if i=j then atX 10 else 0)-adj 0 i j=
    ∑ v:I 0,lo 0 10 i v*up 0 10 v j := by decide +kernel
private lemma cert11 : ∀ (i j:I 0),(if i=j then atX 11 else 0)-adj 0 i j=
    ∑ v:I 0,lo 0 11 i v*up 0 11 v j := by decide +kernel
private lemma cert12 : ∀ (i j:I 0),(if i=j then atX 12 else 0)-adj 0 i j=
    ∑ v:I 0,lo 0 12 i v*up 0 12 v j := by decide +kernel
private lemma cert13 : ∀ (i j:I 0),(if i=j then atX 13 else 0)-adj 0 i j=
    ∑ v:I 0,lo 0 13 i v*up 0 13 v j := by decide +kernel
private lemma cert14 : ∀ (i j:I 0),(if i=j then atX 14 else 0)-adj 0 i j=
    ∑ v:I 0,lo 0 14 i v*up 0 14 v j := by decide +kernel
private lemma cert15 : ∀ (i j:I 0),(if i=j then atX 15 else 0)-adj 0 i j=
    ∑ v:I 0,lo 0 15 i v*up 0 15 v j := by decide +kernel
private lemma cert16 : ∀ (i j:I 0),(if i=j then atX 16 else 0)-adj 0 i j=
    ∑ v:I 0,lo 0 16 i v*up 0 16 v j := by decide +kernel
private lemma cert17 : ∀ (i j:I 0),(if i=j then atX 17 else 0)-adj 0 i j=
    ∑ v:I 0,lo 0 17 i v*up 0 17 v j := by decide +kernel
private lemma cert18 : ∀ (i j:I 0),(if i=j then atX 18 else 0)-adj 0 i j=
    ∑ v:I 0,lo 0 18 i v*up 0 18 v j := by decide +kernel
private lemma cert19 : ∀ (i j:I 0),(if i=j then atX 19 else 0)-adj 0 i j=
    ∑ v:I 0,lo 0 19 i v*up 0 19 v j := by decide +kernel
private lemma cert20 : ∀ (i j:I 0),(if i=j then atX 20 else 0)-adj 0 i j=
    ∑ v:I 0,lo 0 20 i v*up 0 20 v j := by decide +kernel
private lemma cert21 : ∀ (i j:I 0),(if i=j then atX 21 else 0)-adj 0 i j=
    ∑ v:I 0,lo 0 21 i v*up 0 21 v j := by decide +kernel
private lemma cert22 : ∀ (i j:I 1),(if i=j then atX 0 else 0)-adj 1 i j=
    ∑ v:I 1,lo 1 0 i v*up 1 0 v j := by decide +kernel
private lemma cert23 : ∀ (i j:I 1),(if i=j then atX 1 else 0)-adj 1 i j=
    ∑ v:I 1,lo 1 1 i v*up 1 1 v j := by decide +kernel
private lemma cert24 : ∀ (i j:I 1),(if i=j then atX 2 else 0)-adj 1 i j=
    ∑ v:I 1,lo 1 2 i v*up 1 2 v j := by decide +kernel
private lemma cert25 : ∀ (i j:I 1),(if i=j then atX 3 else 0)-adj 1 i j=
    ∑ v:I 1,lo 1 3 i v*up 1 3 v j := by decide +kernel
private lemma cert26 : ∀ (i j:I 1),(if i=j then atX 4 else 0)-adj 1 i j=
    ∑ v:I 1,lo 1 4 i v*up 1 4 v j := by decide +kernel
private lemma cert27 : ∀ (i j:I 1),(if i=j then atX 5 else 0)-adj 1 i j=
    ∑ v:I 1,lo 1 5 i v*up 1 5 v j := by decide +kernel
private lemma cert28 : ∀ (i j:I 1),(if i=j then atX 6 else 0)-adj 1 i j=
    ∑ v:I 1,lo 1 6 i v*up 1 6 v j := by decide +kernel
private lemma cert29 : ∀ (i j:I 1),(if i=j then atX 7 else 0)-adj 1 i j=
    ∑ v:I 1,lo 1 7 i v*up 1 7 v j := by decide +kernel
private lemma cert30 : ∀ (i j:I 1),(if i=j then atX 8 else 0)-adj 1 i j=
    ∑ v:I 1,lo 1 8 i v*up 1 8 v j := by decide +kernel
private lemma cert31 : ∀ (i j:I 1),(if i=j then atX 9 else 0)-adj 1 i j=
    ∑ v:I 1,lo 1 9 i v*up 1 9 v j := by decide +kernel
private lemma cert32 : ∀ (i j:I 1),(if i=j then atX 10 else 0)-adj 1 i j=
    ∑ v:I 1,lo 1 10 i v*up 1 10 v j := by decide +kernel
private lemma cert33 : ∀ (i j:I 1),(if i=j then atX 11 else 0)-adj 1 i j=
    ∑ v:I 1,lo 1 11 i v*up 1 11 v j := by decide +kernel
private lemma cert34 : ∀ (i j:I 1),(if i=j then atX 12 else 0)-adj 1 i j=
    ∑ v:I 1,lo 1 12 i v*up 1 12 v j := by decide +kernel
private lemma cert35 : ∀ (i j:I 1),(if i=j then atX 13 else 0)-adj 1 i j=
    ∑ v:I 1,lo 1 13 i v*up 1 13 v j := by decide +kernel
private lemma cert36 : ∀ (i j:I 1),(if i=j then atX 14 else 0)-adj 1 i j=
    ∑ v:I 1,lo 1 14 i v*up 1 14 v j := by decide +kernel
private lemma cert37 : ∀ (i j:I 1),(if i=j then atX 15 else 0)-adj 1 i j=
    ∑ v:I 1,lo 1 15 i v*up 1 15 v j := by decide +kernel
private lemma cert38 : ∀ (i j:I 1),(if i=j then atX 16 else 0)-adj 1 i j=
    ∑ v:I 1,lo 1 16 i v*up 1 16 v j := by decide +kernel
private lemma cert39 : ∀ (i j:I 1),(if i=j then atX 17 else 0)-adj 1 i j=
    ∑ v:I 1,lo 1 17 i v*up 1 17 v j := by decide +kernel
private lemma cert40 : ∀ (i j:I 1),(if i=j then atX 18 else 0)-adj 1 i j=
    ∑ v:I 1,lo 1 18 i v*up 1 18 v j := by decide +kernel
private lemma cert41 : ∀ (i j:I 1),(if i=j then atX 19 else 0)-adj 1 i j=
    ∑ v:I 1,lo 1 19 i v*up 1 19 v j := by decide +kernel
private lemma cert42 : ∀ (i j:I 1),(if i=j then atX 20 else 0)-adj 1 i j=
    ∑ v:I 1,lo 1 20 i v*up 1 20 v j := by decide +kernel
private lemma cert43 : ∀ (i j:I 1),(if i=j then atX 21 else 0)-adj 1 i j=
    ∑ v:I 1,lo 1 21 i v*up 1 21 v j := by decide +kernel
private lemma cert44 : ∀ (i j:I 2),(if i=j then atX 0 else 0)-adj 2 i j=
    ∑ v:I 2,lo 2 0 i v*up 2 0 v j := by decide +kernel
private lemma cert45 : ∀ (i j:I 2),(if i=j then atX 1 else 0)-adj 2 i j=
    ∑ v:I 2,lo 2 1 i v*up 2 1 v j := by decide +kernel
private lemma cert46 : ∀ (i j:I 2),(if i=j then atX 2 else 0)-adj 2 i j=
    ∑ v:I 2,lo 2 2 i v*up 2 2 v j := by decide +kernel
private lemma cert47 : ∀ (i j:I 2),(if i=j then atX 3 else 0)-adj 2 i j=
    ∑ v:I 2,lo 2 3 i v*up 2 3 v j := by decide +kernel
private lemma cert48 : ∀ (i j:I 2),(if i=j then atX 4 else 0)-adj 2 i j=
    ∑ v:I 2,lo 2 4 i v*up 2 4 v j := by decide +kernel
private lemma cert49 : ∀ (i j:I 2),(if i=j then atX 5 else 0)-adj 2 i j=
    ∑ v:I 2,lo 2 5 i v*up 2 5 v j := by decide +kernel
private lemma cert50 : ∀ (i j:I 2),(if i=j then atX 6 else 0)-adj 2 i j=
    ∑ v:I 2,lo 2 6 i v*up 2 6 v j := by decide +kernel
private lemma cert51 : ∀ (i j:I 2),(if i=j then atX 7 else 0)-adj 2 i j=
    ∑ v:I 2,lo 2 7 i v*up 2 7 v j := by decide +kernel
private lemma cert52 : ∀ (i j:I 2),(if i=j then atX 8 else 0)-adj 2 i j=
    ∑ v:I 2,lo 2 8 i v*up 2 8 v j := by decide +kernel
private lemma cert53 : ∀ (i j:I 2),(if i=j then atX 9 else 0)-adj 2 i j=
    ∑ v:I 2,lo 2 9 i v*up 2 9 v j := by decide +kernel
private lemma cert54 : ∀ (i j:I 2),(if i=j then atX 10 else 0)-adj 2 i j=
    ∑ v:I 2,lo 2 10 i v*up 2 10 v j := by decide +kernel
private lemma cert55 : ∀ (i j:I 2),(if i=j then atX 11 else 0)-adj 2 i j=
    ∑ v:I 2,lo 2 11 i v*up 2 11 v j := by decide +kernel
private lemma cert56 : ∀ (i j:I 2),(if i=j then atX 12 else 0)-adj 2 i j=
    ∑ v:I 2,lo 2 12 i v*up 2 12 v j := by decide +kernel
private lemma cert57 : ∀ (i j:I 2),(if i=j then atX 13 else 0)-adj 2 i j=
    ∑ v:I 2,lo 2 13 i v*up 2 13 v j := by decide +kernel
private lemma cert58 : ∀ (i j:I 2),(if i=j then atX 14 else 0)-adj 2 i j=
    ∑ v:I 2,lo 2 14 i v*up 2 14 v j := by decide +kernel
private lemma cert59 : ∀ (i j:I 2),(if i=j then atX 15 else 0)-adj 2 i j=
    ∑ v:I 2,lo 2 15 i v*up 2 15 v j := by decide +kernel
private lemma cert60 : ∀ (i j:I 2),(if i=j then atX 16 else 0)-adj 2 i j=
    ∑ v:I 2,lo 2 16 i v*up 2 16 v j := by decide +kernel
private lemma cert61 : ∀ (i j:I 2),(if i=j then atX 17 else 0)-adj 2 i j=
    ∑ v:I 2,lo 2 17 i v*up 2 17 v j := by decide +kernel
private lemma cert62 : ∀ (i j:I 2),(if i=j then atX 18 else 0)-adj 2 i j=
    ∑ v:I 2,lo 2 18 i v*up 2 18 v j := by decide +kernel
private lemma cert63 : ∀ (i j:I 2),(if i=j then atX 19 else 0)-adj 2 i j=
    ∑ v:I 2,lo 2 19 i v*up 2 19 v j := by decide +kernel
private lemma cert64 : ∀ (i j:I 2),(if i=j then atX 20 else 0)-adj 2 i j=
    ∑ v:I 2,lo 2 20 i v*up 2 20 v j := by decide +kernel
private lemma cert65 : ∀ (i j:I 2),(if i=j then atX 21 else 0)-adj 2 i j=
    ∑ v:I 2,lo 2 21 i v*up 2 21 v j := by decide +kernel
private lemma decomp (k : Fin 3) (t : Fin 22) : b k t=lo k t*up k t := by
  apply Matrix.ext; intro i j; rw [eB,Matrix.mul_apply]; fin_cases k
  · fin_cases t
    · exact cert0 i j
    · exact cert1 i j
    · exact cert2 i j
    · exact cert3 i j
    · exact cert4 i j
    · exact cert5 i j
    · exact cert6 i j
    · exact cert7 i j
    · exact cert8 i j
    · exact cert9 i j
    · exact cert10 i j
    · exact cert11 i j
    · exact cert12 i j
    · exact cert13 i j
    · exact cert14 i j
    · exact cert15 i j
    · exact cert16 i j
    · exact cert17 i j
    · exact cert18 i j
    · exact cert19 i j
    · exact cert20 i j
    · exact cert21 i j
  · fin_cases t
    · exact cert22 i j
    · exact cert23 i j
    · exact cert24 i j
    · exact cert25 i j
    · exact cert26 i j
    · exact cert27 i j
    · exact cert28 i j
    · exact cert29 i j
    · exact cert30 i j
    · exact cert31 i j
    · exact cert32 i j
    · exact cert33 i j
    · exact cert34 i j
    · exact cert35 i j
    · exact cert36 i j
    · exact cert37 i j
    · exact cert38 i j
    · exact cert39 i j
    · exact cert40 i j
    · exact cert41 i j
    · exact cert42 i j
    · exact cert43 i j
  · fin_cases t
    · exact cert44 i j
    · exact cert45 i j
    · exact cert46 i j
    · exact cert47 i j
    · exact cert48 i j
    · exact cert49 i j
    · exact cert50 i j
    · exact cert51 i j
    · exact cert52 i j
    · exact cert53 i j
    · exact cert54 i j
    · exact cert55 i j
    · exact cert56 i j
    · exact cert57 i j
    · exact cert58 i j
    · exact cert59 i j
    · exact cert60 i j
    · exact cert61 i j
    · exact cert62 i j
    · exact cert63 i j
    · exact cert64 i j
    · exact cert65 i j
private lemma atScalar (k : Fin 3) (t : Fin 22) : (adj k).charpoly.eval (atX t)=rhs k (atX t) := by
  rw [Matrix.eval_charpoly]; change (b k t).det= _
  rw [decomp,Matrix.det_mul,Matrix.det_of_isLowerTriangular _ (low k t),
    Matrix.det_of_isUpperTriangular (high k t)]
  fin_cases k
  · exact (by decide +kernel : ∀ t:Fin 22,(∏ i:I 0,lo 0 t i i)*(∏ i:I 0,up 0 t i i)=rhs 0 (atX t)) t
  · exact (by decide +kernel : ∀ t:Fin 22,(∏ i:I 1,lo 1 t i i)*(∏ i:I 1,up 1 t i i)=rhs 1 (atX t)) t
  · exact (by decide +kernel : ∀ t:Fin 22,(∏ i:I 2,lo 2 t i i)*(∏ i:I 2,up 2 t i i)=rhs 2 (atX t)) t
private lemma degree0 : (rhs 0 (X:ℚ[X])).natDegree=14 := by
  let f : ℚ[X] := X^14-13*X^12+65*X^10-158*X^8+193*X^6-108*X^4+20*X^2
  have eq : rhs 0 (X:ℚ[X])=f := by norm_num [rhs,e,commonP,rest,cubic,f]; ring
  rw [eq]; dsimp [f]; compute_degree!
private lemma degree1 : (rhs 1 (X:ℚ[X])).natDegree=19 := by
  let f : ℚ[X] := X^19-18*X^17+135*X^15-548*X^13+1309*X^11-1874*X^9+1568*X^7-712*X^5+149*X^3-10*X^1
  have eq : rhs 1 (X:ℚ[X])=f := by norm_num [rhs,e,commonP,rest,cubic,f]; ring
  rw [eq]; dsimp [f]; compute_degree!
private lemma degree2 : (rhs 2 (X:ℚ[X])).natDegree=21 := by
  let f : ℚ[X] :=
    X^21-20*X^19+170*X^17-802*X^15+2301*X^13-4138*X^11+4638*X^9-3118*X^7+1157*X^5-199*X^3+10*X^1
  have eq : rhs 2 (X:ℚ[X])=f := by norm_num [rhs,e,commonP,rest,cubic,f]; ring
  rw [eq]; dsimp [f]; compute_degree!
private lemma poly (k : Fin 3) : (adj k).charpoly=rhs k (X:ℚ[X]) := by
  let es:=Finset.univ.image atX; have card : es.card=22 := by decide +kernel
  apply eq_of_degree_sub_lt_of_eval_finset_eq es
  · apply lt_of_le_of_lt (degree_sub_le ..); rw [card,max_lt_iff]; constructor
    · rw [Matrix.charpoly_degree_eq_dim,Fintype.card_fin]; fin_cases k <;> decide
    · apply lt_of_le_of_lt Polynomial.degree_le_natDegree
      have e : (rhs k (X:ℚ[X])).natDegree=deg k := by
        fin_cases k
        · exact degree0
        · exact degree1
        · exact degree2
      rw [e]; exact_mod_cast (by decide : ∀ k:Fin 3,deg k<22) k
  · intro x h; obtain ⟨t,_,rfl⟩:=Finset.mem_image.mp h; rw [atScalar]
    fin_cases k <;> simp [rhs,e,commonP,rest,cubic,eval_ofNat]
private lemma cop : IsCoprime (rest 0 (X:ℚ[X])) (rest 1 (X:ℚ[X])) := by
  refine ⟨-(X^3-5*X^2+5*X),1,?_⟩; norm_num [rest]; ring
private lemma positive (k : Fin 3) (y : ℝ) (h : 4 ≤ y) : 0<rest k y := by
  obtain ⟨t,ht,rfl⟩:=le_iff_exists_nonneg_add.mp h
  have p2 := sq_nonneg t
  have p3 := mul_nonneg ht p2
  have p4 := sq_nonneg (t^2)
  have p5 := mul_nonneg ht p4
  fin_cases k <;> simp [rest] <;> ring_nf <;> first | positivity | nlinarith
private lemma inc {x y : ℝ} (hx : 4 ≤ x) (h : x < y) : cubic x<cubic y := by
  have eq : cubic y-cubic x=(y-x)*((x-4)^2+(x-4)*(y-4)+(y-4)^2+4*(x-4)+4*(y-4)+1) := by
    unfold cubic; ring
  have hy : 0≤y-4 := by linarith
  have a : 0≤x-4 := by linarith
  have z : 0<cubic y-cubic x := eq ▸ mul_pos (sub_pos.mpr h) (by positivity)
  linarith
public def beta (z : ℂ) := 3+z^2+z^3+z^10+z^11
private lemma cyclo (z : ℂ) (hz : IsPrimitiveRoot z 13) : cubic (beta z)=0 := by
  have rel:=hz.geom_sum_eq_zero (by decide : 1<13); norm_num [Finset.sum_range_succ] at rel
  unfold beta cubic
  linear_combination
    ((1)*z^0+(-1)*z^1+(-4)*z^2+(5)*z^4+(1)*z^5+(1)*z^7+(-2)*z^9+(-5)*z^10+(6)*z^12+
      (3)*z^13+(-1)*z^17+(-2)*z^18+(2)*z^20+(1)*z^21)*rel
private lemma evalReal (k : Fin 3) (x : ℝ) :
    (adj k).charpoly.eval₂ (algebraMap ℚ ℝ) x=rhs k x := by
  rw [poly]; fin_cases k <;> simp [rhs,e,cubic,commonP,rest,eval₂_ofNat]
public def spectrum (k : Fin 3) : Set ℝ := {y | ∃ x : ℝ,
  (adj k).charpoly.eval₂ (algebraMap ℚ ℝ) x=0 ∧ x^2=y}
private lemma largest : ∃ y:ℝ,4<y ∧ cubic y=0 ∧
    (∀ z:ℝ,4<z → cubic z=0 → z=y) ∧ ∀ k:Fin 3,IsGreatest (spectrum k) y := by
  have co : Continuous (cubic (A:=ℝ)) := by unfold cubic; fun_prop
  have s4:cubic (4:ℝ)<0 := by norm_num [cubic]
  have s5:0<cubic (5:ℝ) := by norm_num [cubic]
  obtain ⟨y,hy,hz⟩:=intermediate_value_Icc (by norm_num : (4:ℝ)≤5) co.continuousOn ⟨s4.le,s5.le⟩
  have gt : 4<y := lt_of_le_of_ne hy.1 (by rintro rfl; linarith)
  have one (z:ℝ) (h:4<z) (v:cubic z=0) : z=y := by
    rcases lt_trichotomy z y with a|a|a
    · have := inc h.le a; linarith
    · exact a
    · have := inc gt.le a; linarith
  refine ⟨y,gt,hz,one,?_⟩; intro k; constructor
  · refine ⟨Real.sqrt y,?_,Real.sq_sqrt (by linarith)⟩
    rw [evalReal,rhs,Real.sq_sqrt (by linarith),commonP,hz]; ring
  · rintro _ ⟨x,hx,rfl⟩; by_contra! h
    have four : 4<x^2 := gt.trans h
    have pos : 0<rest k (x^2) := positive k _ four.le
    rw [evalReal,rhs,commonP] at hx
    have hzero : cubic (x^2)=0 := by
      rcases mul_eq_zero.mp hx with z|z
      · rcases mul_eq_zero.mp z with z|z
        · have := eq_zero_of_pow_eq_zero z; nlinarith
        · rcases mul_eq_zero.mp z with z|z
          · rcases mul_eq_zero.mp z with z|z <;> linarith
          · exact z
      · linarith
    have := one _ four hzero; linarith
private lemma conjugates (z : ℂ) (hz : IsPrimitiveRoot z 13) (x : ℂ) :
    cubic x=0 ↔ x=beta z ∨ x=beta (z^2) ∨ x=beta (z^4) := by
  have rel:=hz.geom_sum_eq_zero (by decide : 1<13); norm_num [Finset.sum_range_succ] at rel
  have sum : beta z+beta (z^2)+beta (z^4)=8 := by
    unfold beta; linear_combination (
      (1)*z^0+(-1)*z^1+(1)*z^2+(-1)*z^5+(1)*z^6+(-1)*z^7+(1)*z^8+(-1)*z^9+(1)*z^10
      +(-1)*z^14+(1)*z^15+(-1)*z^18+(1)*z^19+(-1)*z^27+(1)*z^28+(-1)*z^31+(1)*z^32)*rel
  have pairs : beta z*beta (z^2)+beta (z^2)*beta (z^4)+beta z*beta (z^4)=17 := by
    unfold beta; linear_combination (
      (10)*z^0+(-10)*z^1+(6)*z^2+(-6)*z^5+(7)*z^6+(-6)*z^7+(6)*z^8+(-6)*z^9+(6)*z^10
      +(3)*z^13+(-7)*z^14+(5)*z^15+(-1)*z^17+(-5)*z^18+(6)*z^19+(-1)*z^20+(2)*z^22
      +(-1)*z^24+(2)*z^26+(-7)*z^27+(6)*z^28+(-1)*z^29+(1)*z^30+(-6)*z^31+(7)*z^32
      +(-2)*z^33+(1)*z^35+(-1)*z^37+(2)*z^39+(-1)*z^40+(1)*z^43+(-1)*z^47+(1)*z^48
      +(-1)*z^49+(1)*z^50+(-1)*z^51+(1)*z^52+(-1)*z^53+(1)*z^54)*rel
  have prod : beta z*beta (z^2)*beta (z^4)=5 := by
    unfold beta; linear_combination (
      (22)*z^0+(-22)*z^1+(9)*z^2+(-9)*z^5+(12)*z^6+(-9)*z^7+(9)*z^8+(-9)*z^9
      +(9)*z^10+(10)*z^13+(-12)*z^14+(6)*z^15+(-3)*z^17+(-6)*z^18+(9)*z^19+(-3)*z^20
      +(6)*z^22+(-3)*z^24+(7)*z^26+(-12)*z^27+(9)*z^28+(-3)*z^29+(3)*z^30+(-9)*z^31
      +(12)*z^32+(-6)*z^33+(3)*z^35+(-3)*z^37+(7)*z^39+(-3)*z^40+(3)*z^43+(-3)*z^47
      +(3)*z^48+(-3)*z^49+(3)*z^50+(-3)*z^51+(4)*z^52+(-3)*z^53+(3)*z^54+(1)*z^65)*rel
  have eq : cubic x=(x-beta z)*(x-beta (z^2))*(x-beta (z^4)) := by
    unfold cubic; linear_combination x^2*sum-x*pairs+prod
  rw [eq]; simp only [mul_eq_zero,sub_eq_zero,or_assoc]
end
end PersiflageSpiders
open PersiflageSpiders

/-- **A common cubic factor for the squared spectra of three spiders.**
For the trees with three arms of lengths $(3,3,7),(2,8,8),(2,7,11)$ the adjacency
polynomials have the form $X^e g(X^2)h(X^2)$, with $e=2,1,1$ and
$g(Y)=(Y-1)(Y-2)(Y^3-8Y^2+17Y-5)$. The remaining factors $h$ are $Y-2$,
$Y^4-7Y^3+15Y^2-10Y+1$, and $Y^5-9Y^4+28Y^3-35Y^2+15Y-1$. They have no common
factor of positive degree and are positive for $Y\ge4$. The common largest squared
eigenvalue is the unique root above 4 of the cubic. Its conjugates are the values of
$3+\zeta^2+\zeta^3+\zeta^{-3}+\zeta^{-2}$ for primitive thirteenth roots $\zeta$.

Source: Frank Calegari, *Persiflage: Math Blog Posts*,
[§66, “Abelian spiders”, pp. 139–141](https://www.math.uchicago.edu/~fcale/papers/blog.pdf#page=141). -/
public theorem a_common_cubic_factor_for_the_squared_spectra_of_three_spiders :
    (∀ k:Fin 3,(adj k).charpoly=rhs k (Polynomial.X:Polynomial ℚ)) ∧
    IsCoprime (rest 0 (Polynomial.X:Polynomial ℚ)) (rest 1 (Polynomial.X:Polynomial ℚ)) ∧
    (∀ k:Fin 3,∀ y:ℝ,4≤y → 0<rest k y) ∧ (∀ x y:ℝ,4≤x → x<y → cubic x<cubic y) ∧
    cubic (4:ℝ)<0 ∧ 0<cubic (5:ℝ) ∧ (∀ z:ℂ,IsPrimitiveRoot z 13 → cubic (beta z)=0) ∧
    (∃ y:ℝ,4<y ∧ cubic y=0 ∧ (∀ z:ℝ,4<z → cubic z=0 → z=y) ∧
      ∀ k:Fin 3,IsGreatest (spectrum k) y) ∧
    (∀ z:ℂ,IsPrimitiveRoot z 13 → ∀ x:ℂ,cubic x=0 ↔
      x=beta z ∨ x=beta (z^2) ∨ x=beta (z^4)) :=
  ⟨poly,cop,positive,fun _ _ => inc,by norm_num [cubic],by norm_num [cubic],cyclo,largest,
    conjugates⟩
end MetaMathlibExt
