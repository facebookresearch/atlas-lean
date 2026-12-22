/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace MetaMathlibExt
namespace LenstraGrid
public abbrev Grid := Fin 61 × Fin 61
public abbrev A := QuadraticAlgebra ℤ (-41) 1
public def form (x y : ℤ) := x*x+x*y+41*y*y
public def hit (a : Grid) (j : ℕ) := ∃ x y : ℤ,
  x%61 = ((j*a.1.val)%61 : ℕ) ∧ y%61 = ((j*a.2.val)%61 : ℕ) ∧ form x y < 61^2
private def check (a b : ℕ) :=
  let x : ℤ := a
  let y : ℤ := b
  [x-122,x-61,x,x+61].any (fun u => [y-61,y].any fun v => decide (form u v < 61^2))
private lemma check_eq (a b : ℕ) (ha : a < 61) (hb : b < 61) :
    check a b = true ↔ ∃ x y : ℤ, x%61 = a ∧ y%61 = b ∧ form x y < 61^2 := by
  unfold check; simp only [List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨x,hx,y,hy,small⟩; refine ⟨x,y,?_,?_,small⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx; omega
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hy; omega
  · rintro ⟨x,y,hx,hy,small⟩
    have id : 4*form x y = (2*x+y)^2+163*y^2 := by unfold form; ring
    have y1 : -10 ≤ y ∧ y ≤ 10 := by constructor <;> by_contra! z <;> nlinarith [sq_nonneg (2*x+y)]
    have h1 : -122 < 2*x+y ∧ 2*x+y < 122 := by
      constructor <;> by_contra! z <;> nlinarith [sq_nonneg y]
    refine ⟨x,?_,y,?_,small⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false]; omega
    · simp only [List.mem_cons,List.not_mem_nil,or_false]; omega
private def tests (a : Grid) (j : ℕ) := check ((j*a.1.val)%61) ((j*a.2.val)%61)
private lemma matchesHit (a : Grid) (j : ℕ) : tests a j = true ↔ hit a j :=
  check_eq _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
private def entryWordsPart0 : Array ℕ := #[167981955340520770155869734036672391609384735305,
    404522871841908322992845352869709953683259953737,
    482817505225752331802273320231474401985810848036,
    209391254143385277098721100743785302123386615517,
    313382821071487868322487529832841978610058863762,
    522576548057910739314380597541322174814214511323,
    104392974095180202405293027948220667661703301412,
    104394915357332275370987041084051982194356720201,
    520333332030461283938207400629304096698969395785,
    313229746081729627638376604146609517776232288885,
    208785966662600706420431391977327832476098644251,
    518702596258678073671995708402318063749198363498,
    417597401613117568433267627700375044387433424018,
    104392974095064497687303614037882282966716364507,
    104392974154286347888099889370933092236720753006,
    105386551927024750371357968904130206792444842569,
    417368005403747735428072036332528199531892085321,
    339200706115687491532684470398154641028810074980,
    208862308331244209746002905526082101065276339931,
    313182108204560099748494209475293984787130668178,
    419226532028470382686036978083026300734641089387,
    104392974095066301464953993251398661543010613028,
    104393004416653604272588935334503851123329392009,
    613283230020302947130254995236336497719576400457,
    313179700073460869229850779435226205830269669961,
    208785950520455560435844712037895209898632206628,
    213628395816200093126530117109101549319260845805,
    314810461450045254966532655414280490321537737874,
    533994529599558418411124128387117325055798466267,
    104392974102635975600872728165416083611041286445,
    104520002474681526246746175491643870626260390473,
    417568710583251543608716821198955286672393409097]
private def entryWordsPart1 : Array ℕ := #[313577149878033194817807470471284366817506925997,
    208786095969902732526714715512778302119264536795,
    495866676731546450642620595514398371368343034514,
    417597750062261295474267776242198031515735630997,
    104392974095064725220682532461566950182749058780,
    104392977971662993212340426548704591411600837494,
    169431504458984923899545457577331543135062626889,
    415940768312964269925026877287785906499274183241,
    517071449819126203413935698864605158238932654884,
    208861611434286024808941554253830250181440943835,
    313204415077998151438517263146354928292736607378,
    522041330173146004359138785112930616868751354715,
    104392974095182803625562627090865882112793098532,
    104394958998566602014500842172996254759122297417,
    520333680477016650995156951574494756337961177673,
    313185275259760500617987981652629255907516387958,
    208785950499187953068111007772418314317981960483,
    521557086198075767648177859290026484177906284397,
    326228444608034176889456856526725180474536830098,
    561112235760971659706421264593914921483578554075,
    104392974155636345705139423132286713222415927597,
    104517171324059526184150048157783964577551389257,
    417546410008194196479430212720636779855469646409,
    316431645264005233604776464934072396314088611180,
    208795493207768390987521267083868738715655489243,
    313179320525010463694581985766144204357294281874,
    417776983590565892181742902683825474696446027117,
    104392974095064720150077713715024513450688493284,
    104392977886592360917588834834484477179192335241,
    168004256085719300779012176449309751492527559241,
    404522871841908322992845352878933325720114729545,
    482817505225752331802428062736385074520173239076]
private def entryWordsPart2 : Array ℕ := #[209391254143387873247150368157599567371551225565,
    313382864627630834202610853144791729876389930130,
    522576548057910739314378179689682945555865098971,
    104392974095180161840473820644879819767200729380,
    104394914676767541529110114157302767330820297289,
    508915350488813604889741112873707854132930712137,1227133557]
private def entryWords (n : ℕ) : ℕ := ((#[entryWordsPart0,entryWordsPart1,entryWordsPart2] :
    Array (Array ℕ))[n/32]!).getD (n%32) 0
private def entry (n : ℕ) : ℕ :=
  (entryWords (n / 53) >>> (3 * (n % 53))) % 8
public def first (a : Grid) := entry (61*a.1.val+a.2.val)
public def hardest (a : Grid) := a.2=10 ∨ a.2=51 ∨
  (a.2=9 ∧ 16≤a.1.val ∧ a.1.val≤36) ∨ (a.2=52 ∧ 25≤a.1.val ∧ a.1.val≤45)
private instance hardDec (a : Grid) : Decidable (hardest a) := by unfold hardest; infer_instance
private def verify (i : ℕ) :=
  let a : Grid := (Fin.ofNat 61 (i/61),Fin.ofNat 61 (i%61))
  let t := first a
  0<t ∧ t≤6 ∧ tests a t ∧ (∀ j : Fin 6, 0<j.val → j.val<t → tests a j.val=false) ∧
    (t=6 ↔ hardest a)
private instance verDec (i : ℕ) : Decidable (verify i) := by unfold verify; infer_instance
private lemma verifiedAt0 : ∀ u : Fin 100, verify (0 + u.val) := by decide +kernel
private lemma verifiedAt100 : ∀ u : Fin 100, verify (100 + u.val) := by decide +kernel
private lemma verifiedAt200 : ∀ u : Fin 100, verify (200 + u.val) := by decide +kernel
private lemma verifiedAt300 : ∀ u : Fin 100, verify (300 + u.val) := by decide +kernel
private lemma verifiedAt400 : ∀ u : Fin 100, verify (400 + u.val) := by decide +kernel
private lemma verifiedAt500 : ∀ u : Fin 100, verify (500 + u.val) := by decide +kernel
private lemma verifiedAt600 : ∀ u : Fin 100, verify (600 + u.val) := by decide +kernel
private lemma verifiedAt700 : ∀ u : Fin 100, verify (700 + u.val) := by decide +kernel
private lemma verifiedAt800 : ∀ u : Fin 100, verify (800 + u.val) := by decide +kernel
private lemma verifiedAt900 : ∀ u : Fin 100, verify (900 + u.val) := by decide +kernel
private lemma verifiedAt1000 : ∀ u : Fin 100, verify (1000 + u.val) := by decide +kernel
private lemma verifiedAt1100 : ∀ u : Fin 100, verify (1100 + u.val) := by decide +kernel
private lemma verifiedAt1200 : ∀ u : Fin 100, verify (1200 + u.val) := by decide +kernel
private lemma verifiedAt1300 : ∀ u : Fin 100, verify (1300 + u.val) := by decide +kernel
private lemma verifiedAt1400 : ∀ u : Fin 100, verify (1400 + u.val) := by decide +kernel
private lemma verifiedAt1500 : ∀ u : Fin 100, verify (1500 + u.val) := by decide +kernel
private lemma verifiedAt1600 : ∀ u : Fin 100, verify (1600 + u.val) := by decide +kernel
private lemma verifiedAt1700 : ∀ u : Fin 100, verify (1700 + u.val) := by decide +kernel
private lemma verifiedAt1800 : ∀ u : Fin 100, verify (1800 + u.val) := by decide +kernel
private lemma verifiedAt1900 : ∀ u : Fin 100, verify (1900 + u.val) := by decide +kernel
private lemma verifiedAt2000 : ∀ u : Fin 100, verify (2000 + u.val) := by decide +kernel
private lemma verifiedAt2100 : ∀ u : Fin 100, verify (2100 + u.val) := by decide +kernel
private lemma verifiedAt2200 : ∀ u : Fin 100, verify (2200 + u.val) := by decide +kernel
private lemma verifiedAt2300 : ∀ u : Fin 100, verify (2300 + u.val) := by decide +kernel
private lemma verifiedAt2400 : ∀ u : Fin 100, verify (2400 + u.val) := by decide +kernel
private lemma verifiedAt2500 : ∀ u : Fin 100, verify (2500 + u.val) := by decide +kernel
private lemma verifiedAt2600 : ∀ u : Fin 100, verify (2600 + u.val) := by decide +kernel
private lemma verifiedAt2700 : ∀ u : Fin 100, verify (2700 + u.val) := by decide +kernel
private lemma verifiedAt2800 : ∀ u : Fin 100, verify (2800 + u.val) := by decide +kernel
private lemma verifiedAt2900 : ∀ u : Fin 100, verify (2900 + u.val) := by decide +kernel
private lemma verifiedAt3000 : ∀ u : Fin 100, verify (3000 + u.val) := by decide +kernel
private lemma verifiedAt3100 : ∀ u : Fin 100, verify (3100 + u.val) := by decide +kernel
private lemma verifiedAt3200 : ∀ u : Fin 100, verify (3200 + u.val) := by decide +kernel
private lemma verifiedAt3300 : ∀ u : Fin 100, verify (3300 + u.val) := by decide +kernel
private lemma verifiedAt3400 : ∀ u : Fin 100, verify (3400 + u.val) := by decide +kernel
private lemma verifiedAt3500 : ∀ u : Fin 100, verify (3500 + u.val) := by decide +kernel
private lemma verifiedAt3600 : ∀ u : Fin 100, verify (3600 + u.val) := by decide +kernel
private lemma verifiedAt3700 : ∀ u : Fin 21, verify (3700 + u.val) := by decide +kernel
private lemma verifiedFrom0 (n : ℕ) (lo : 0 ≤ n) (hi : n < 1200) : verify n := by
  by_cases h0 : n < 100
  · exact (show 0 + (n-0) = n by omega) ▸ verifiedAt0 ⟨n - 0, by omega⟩
  by_cases h100 : n < 200
  · exact (show 100 + (n-100) = n by omega) ▸ verifiedAt100 ⟨n - 100, by omega⟩
  by_cases h200 : n < 300
  · exact (show 200 + (n-200) = n by omega) ▸ verifiedAt200 ⟨n - 200, by omega⟩
  by_cases h300 : n < 400
  · exact (show 300 + (n-300) = n by omega) ▸ verifiedAt300 ⟨n - 300, by omega⟩
  by_cases h400 : n < 500
  · exact (show 400 + (n-400) = n by omega) ▸ verifiedAt400 ⟨n - 400, by omega⟩
  by_cases h500 : n < 600
  · exact (show 500 + (n-500) = n by omega) ▸ verifiedAt500 ⟨n - 500, by omega⟩
  by_cases h600 : n < 700
  · exact (show 600 + (n-600) = n by omega) ▸ verifiedAt600 ⟨n - 600, by omega⟩
  by_cases h700 : n < 800
  · exact (show 700 + (n-700) = n by omega) ▸ verifiedAt700 ⟨n - 700, by omega⟩
  by_cases h800 : n < 900
  · exact (show 800 + (n-800) = n by omega) ▸ verifiedAt800 ⟨n - 800, by omega⟩
  by_cases h900 : n < 1000
  · exact (show 900 + (n-900) = n by omega) ▸ verifiedAt900 ⟨n - 900, by omega⟩
  by_cases h1000 : n < 1100
  · exact (show 1000 + (n-1000) = n by omega) ▸ verifiedAt1000 ⟨n - 1000, by omega⟩
  exact (show 1100 + (n-1100) = n by omega) ▸ verifiedAt1100 ⟨n - 1100, by omega⟩
private lemma verifiedFrom1200 (n : ℕ) (lo : 1200 ≤ n) (hi : n < 2400) : verify n := by
  by_cases h1200 : n < 1300
  · exact (show 1200 + (n-1200) = n by omega) ▸ verifiedAt1200 ⟨n - 1200, by omega⟩
  by_cases h1300 : n < 1400
  · exact (show 1300 + (n-1300) = n by omega) ▸ verifiedAt1300 ⟨n - 1300, by omega⟩
  by_cases h1400 : n < 1500
  · exact (show 1400 + (n-1400) = n by omega) ▸ verifiedAt1400 ⟨n - 1400, by omega⟩
  by_cases h1500 : n < 1600
  · exact (show 1500 + (n-1500) = n by omega) ▸ verifiedAt1500 ⟨n - 1500, by omega⟩
  by_cases h1600 : n < 1700
  · exact (show 1600 + (n-1600) = n by omega) ▸ verifiedAt1600 ⟨n - 1600, by omega⟩
  by_cases h1700 : n < 1800
  · exact (show 1700 + (n-1700) = n by omega) ▸ verifiedAt1700 ⟨n - 1700, by omega⟩
  by_cases h1800 : n < 1900
  · exact (show 1800 + (n-1800) = n by omega) ▸ verifiedAt1800 ⟨n - 1800, by omega⟩
  by_cases h1900 : n < 2000
  · exact (show 1900 + (n-1900) = n by omega) ▸ verifiedAt1900 ⟨n - 1900, by omega⟩
  by_cases h2000 : n < 2100
  · exact (show 2000 + (n-2000) = n by omega) ▸ verifiedAt2000 ⟨n - 2000, by omega⟩
  by_cases h2100 : n < 2200
  · exact (show 2100 + (n-2100) = n by omega) ▸ verifiedAt2100 ⟨n - 2100, by omega⟩
  by_cases h2200 : n < 2300
  · exact (show 2200 + (n-2200) = n by omega) ▸ verifiedAt2200 ⟨n - 2200, by omega⟩
  exact (show 2300 + (n-2300) = n by omega) ▸ verifiedAt2300 ⟨n - 2300, by omega⟩
private lemma verifiedFrom2400 (n : ℕ) (lo : 2400 ≤ n) (hi : n < 3600) : verify n := by
  by_cases h2400 : n < 2500
  · exact (show 2400 + (n-2400) = n by omega) ▸ verifiedAt2400 ⟨n - 2400, by omega⟩
  by_cases h2500 : n < 2600
  · exact (show 2500 + (n-2500) = n by omega) ▸ verifiedAt2500 ⟨n - 2500, by omega⟩
  by_cases h2600 : n < 2700
  · exact (show 2600 + (n-2600) = n by omega) ▸ verifiedAt2600 ⟨n - 2600, by omega⟩
  by_cases h2700 : n < 2800
  · exact (show 2700 + (n-2700) = n by omega) ▸ verifiedAt2700 ⟨n - 2700, by omega⟩
  by_cases h2800 : n < 2900
  · exact (show 2800 + (n-2800) = n by omega) ▸ verifiedAt2800 ⟨n - 2800, by omega⟩
  by_cases h2900 : n < 3000
  · exact (show 2900 + (n-2900) = n by omega) ▸ verifiedAt2900 ⟨n - 2900, by omega⟩
  by_cases h3000 : n < 3100
  · exact (show 3000 + (n-3000) = n by omega) ▸ verifiedAt3000 ⟨n - 3000, by omega⟩
  by_cases h3100 : n < 3200
  · exact (show 3100 + (n-3100) = n by omega) ▸ verifiedAt3100 ⟨n - 3100, by omega⟩
  by_cases h3200 : n < 3300
  · exact (show 3200 + (n-3200) = n by omega) ▸ verifiedAt3200 ⟨n - 3200, by omega⟩
  by_cases h3300 : n < 3400
  · exact (show 3300 + (n-3300) = n by omega) ▸ verifiedAt3300 ⟨n - 3300, by omega⟩
  by_cases h3400 : n < 3500
  · exact (show 3400 + (n-3400) = n by omega) ▸ verifiedAt3400 ⟨n - 3400, by omega⟩
  exact (show 3500 + (n-3500) = n by omega) ▸ verifiedAt3500 ⟨n - 3500, by omega⟩
private lemma verifiedFrom3600 (n : ℕ) (lo : 3600 ≤ n) (hi : n < 3721) : verify n := by
  by_cases h3600 : n < 3700
  · exact (show 3600 + (n-3600) = n by omega) ▸ verifiedAt3600 ⟨n - 3600, by omega⟩
  exact (show 3700 + (n-3700) = n by omega) ▸ verifiedAt3700 ⟨n - 3700, by omega⟩
private lemma verified (n : ℕ) (lo : 0 ≤ n) (hi : n < 3721) : verify n := by
  by_cases h0 : n < 1200
  · exact verifiedFrom0 n (by omega) (by omega)
  by_cases h1200 : n < 2400
  · exact verifiedFrom1200 n (by omega) (by omega)
  by_cases h2400 : n < 3600
  · exact verifiedFrom2400 n (by omega) (by omega)
  exact verifiedFrom3600 n (by omega) (by omega)
private lemma dataAt (a : Grid) : 0<first a ∧ first a≤6 ∧ hit a (first a) ∧
    (∀ j : ℕ, 0<j → j<first a → ¬hit a j) ∧ (first a=6 ↔ hardest a) := by
  let n := 61*a.1.val + a.2.val
  have e : (Fin.ofNat 61 (n/61),Fin.ofNat 61 (n%61)) = a := by
    apply Prod.ext <;> apply Fin.ext <;> change _ % 61 = _ <;> dsimp [n] <;> omega
  have z := verified n (by omega) (by dsimp [n]; omega)
  unfold verify at z; simp only [e] at z
  obtain ⟨p,b,h,neg,last⟩ := z
  refine ⟨p,b,(matchesHit ..).mp h,?_,last⟩
  intro j jp jb q
  have t := neg ⟨j,by omega⟩ jp jb
  exact Bool.noConfusion (t.symm.trans ((matchesHit ..).mpr q))
public def counts : Fin 6 → ℕ := ![1117,568,732,568,572,164]
private lemma census : ∀ i : Fin 6, (Finset.univ.filter (fun a : Grid => first
    a=i.val+1)).card = counts i := by
  decide +kernel
end LenstraGrid
open LenstraGrid

/-- **First Hurwitz multipliers at denominator 61 and discriminant minus 163.** Let
$\omega^2=\omega-41$, so that $\mathbb Z[\omega]$ is the quadratic order of discriminant $-163$,
and let $Q(x,y)=x^2+xy+41y^2$; the norm of $x+y\omega$ is $Q(x,y)$ for all integers $x,y$.
For integers $0\le a,b\le 60$, call a positive integer $j$ a multiplier of $(a,b)$ if some
integers $x\equiv ja$ and $y\equiv jb\pmod{61}$ have $Q(x,y)<61^2$. The least multiplier of
every $(a,b)$ is at most $6$. It equals $6$ exactly when $b\in\{10,51\}$, or $b=9$ and
$16\le a\le 36$, or $b=52$ and $25\le a\le 45$. The least multipliers $1,2,3,4,5,6$ occur
for $1117$, $568$, $732$, $568$, $572$ and $164$ of the $61^2$ pairs.

Source: H. W. Lenstra, Jr., *Euclidean Number Fields 2*, Math. Intelligencer 2 (1980),
[(8), p. 75](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1980e/art.pdf#page=3), and *Euclidean Number Fields 3*,
[(7), p. 100](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1980f/art.pdf#page=2).
Lenstra gives the multiplier inequality and the quadratic ring; the exact first multipliers
and their frequencies at denominator $61$ are derived here. -/
public theorem first_hurwitz_multipliers_at_denominator_61_and_discriminant_minus_163 :
    (∀ x y : ℤ, QuadraticAlgebra.norm (⟨x,y⟩ : A) = form x y) ∧
    (∀ a : Grid, 0<first a ∧ first a≤6 ∧ hit a (first a) ∧
      (∀ j : ℕ, 0<j → j<first a → ¬hit a j) ∧ (first a=6 ↔ hardest a)) ∧
    (∀ i : Fin 6, (Finset.univ.filter (fun a : Grid => first a=i.val+1)).card = counts i) := by
  refine ⟨?_,dataAt,census⟩
  intro x y; rw [QuadraticAlgebra.norm_def]; change x*x+1*x*y-(-41)*y*y = form x y
  unfold form; ring
end MetaMathlibExt
