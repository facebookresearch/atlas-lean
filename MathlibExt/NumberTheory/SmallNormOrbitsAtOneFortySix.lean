/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace MetaMathlibExt
namespace NormOneFortySix

private abbrev A := QuadraticAlgebra ℤ 146 0
private abbrev K := QuadraticAlgebra ℚ 146 0
private def point (a b : ℤ) : A := ⟨a,b⟩
private def N (z : A) : ℤ := z.re^2-146*z.im^2
private lemma normE (z : A) : QuadraticAlgebra.norm z=N z := by
  simp [QuadraticAlgebra.norm_def,N]; ring
/-- The positive norm-one unit with coordinates 145 and 12. -/
@[expose] public def unit : (QuadraticAlgebra ℤ 146 0)ˣ :=
  ⟨⟨145,12⟩,⟨145,-12⟩,by decide +kernel,by decide +kernel⟩
private noncomputable def r := Real.sqrt 146
private lemma rr : r^2=146 := Real.sq_sqrt (by norm_num)
private lemma low : 12<r := by have h : 0≤r := Real.sqrt_nonneg _; nlinarith [rr]
private lemma high : r<121/10 := by nlinarith [rr]
private noncomputable def eval : A →+* ℝ where
  toFun z := z.re+(z.im:ℝ)*r
  map_one' := by change (1:ℤ)+(0:ℤ)*(r:ℝ)=1; norm_num
  map_zero' := by change ((0:ℤ):ℝ)+(0:ℤ)*r=0; norm_num
  map_add' x y := by simp; ring
  map_mul' x y := by simp; linear_combination -((x.im:ℝ)*y.im)*rr
private lemma ev (z : A) : eval z=z.re+(z.im:ℝ)*r := rfl
private lemma conj (z : A) : eval z*((z.re:ℝ)-(z.im:ℝ)*r)=N z := by
  rw [ev]; unfold N; push_cast; linear_combination -((z.im:ℝ)^2)*rr
private lemma eu : eval unit.val=145+12*r := by rw [ev]; change ((145:ℤ):ℝ)+((12:ℤ):ℝ)*r=_; norm_num
private lemma gt : 1<eval unit.val := by rw [eu]; linarith [low]
private def signed (b : Bool) (n : ℤ) (x : A) := (if b then (-1:A) else 1)*(↑(unit^n):A)*x
private def related (x y : A) := ∃ b n,signed b n x=y
private lemma epow (n : ℤ) : eval (unit^n).val=eval unit.val^n := by
  have h := congrArg Units.val ((Units.map eval.toMonoidHom).map_zpow unit n)
  exact h.trans (by simp)
private lemma npow (n : ℤ) : N (unit^n).val=1 := by
  have h := congrArg Units.val ((Units.map QuadraticAlgebra.norm).map_zpow unit n)
  have e : Units.map QuadraticAlgebra.norm unit=1 := Units.ext (by decide +kernel)
  rw [e,one_zpow] at h; exact (normE _).symm.trans h
private lemma nsigned (b : Bool) (n : ℤ) (z : A) : N (signed b n z)=N z := by
  unfold signed; rw [←normE,map_mul,map_mul,
    show QuadraticAlgebra.norm (unit^n).val=1 from (normE _).trans (npow n),mul_one]
  cases b <;> simp [normE]
private lemma adjust (z : A) (nz : N z ≠ 0) :
    ∃ b n,1 ≤ eval (signed b n z) ∧ eval (signed b n z) < eval unit.val := by
  have non : eval z≠0 := by
    intro h; have e := conj z; rw [h,zero_mul] at e; exact nz (by exact_mod_cast e.symm)
  obtain ⟨n,lo,hi⟩ := exists_mem_Ico_zpow (abs_pos.mpr non) gt
  let b := decide (eval z<0)
  have p : eval (signed b (-n) z)=|eval z|/(eval unit.val)^n := by
    unfold signed; rw [map_mul,map_mul,epow,zpow_neg,div_eq_mul_inv]
    by_cases h : eval z<0 <;> simp [b,h,abs_of_neg,abs_of_nonneg,le_of_not_gt] <;> ring
  use b,-n; rw [p]; have pos := zpow_pos (zero_lt_one.trans gt) n
  exact ⟨(one_le_div pos).mpr lo,(div_lt_iff₀ pos).mpr (by
    simpa [zpow_add_one₀ (zero_lt_one.trans gt).ne',mul_comm] using hi)⟩
private lemma box (z : A) (Nsmall : |N z| < 50) (lo : 1 ≤ eval z)
    (hi : eval z < eval unit.val) :
    (-171≤z.re ∧ z.re≤171) ∧ (-15≤z.im ∧ z.im≤15) := by
  have e := conj z; have bounds := abs_lt.mp Nsmall
  have small : -(50:ℝ)<N z ∧ (N z:ℝ)<50 := by exact_mod_cast bounds
  have up : eval z<291 := by rw [eu] at hi; linarith [high]
  let c := (z.re:ℝ)-(z.im:ℝ)*r; change eval z*c=N z at e
  have C₁ : -50<c := by
    by_contra! k; nlinarith [mul_nonneg (sub_nonneg.mpr lo) (show 0≤ -c by linarith)]
  have C₂ : c<50 := by
    by_contra! k; nlinarith [mul_nonneg (sub_nonneg.mpr lo) (show 0≤c by linarith)]
  dsimp [c] at C₁ C₂; rw [ev] at lo up
  constructor
  · exact_mod_cast (show (-171:ℝ)≤z.re ∧ (z.re:ℝ)≤171 by constructor <;> linarith)
  · exact_mod_cast (show (-15:ℝ)≤z.im ∧ (z.im:ℝ)≤15 by
      constructor <;> by_contra! k <;> first
        | nlinarith [mul_nonneg (sub_nonneg.mpr low.le) (show 0≤ -(z.im:ℝ)-15 by linarith)]
        | nlinarith [mul_nonneg (sub_nonneg.mpr low.le) (show 0≤(z.im:ℝ)-15 by linarith)])
private def ge0 (x y : ℤ) : Bool :=
  if 0≤y then decide (0≤x ∨ x^2≤146*y^2) else decide (0≤x ∧ 146*y^2≤x^2)
private lemma signTest (x y : ℤ) : ge0 x y=true ↔ 0≤(x:ℝ)+(y:ℝ)*r := by
  have rr' : ((y:ℝ)*r)^2=146*(y:ℝ)^2 := by rw [mul_pow,rr]; ring
  by_cases hy : 0≤y <;> simp only [ge0,hy,ite_true,ite_false,decide_eq_true_eq]
  · have z : 0≤(y:ℝ)*r := mul_nonneg (by exact_mod_cast hy) (by linarith [low])
    by_cases hx : 0≤x
    · simp only [hx,true_or,true_iff]; exact add_nonneg (by exact_mod_cast hx) z
    · have neg : 0≤-(x:ℝ) := by exact_mod_cast (show 0≤ -x by omega)
      rw [or_iff_right hx,←neg_le_iff_add_nonneg']; rw [←sq_le_sq₀ neg z,neg_sq,rr']
      exact_mod_cast Iff.rfl
  · have z : 0≤-((y:ℝ)*r) := by
      apply neg_nonneg.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (le_of_not_ge hy)) (by linarith [low])
    by_cases hx : 0≤x
    · have pos : 0≤(x:ℝ) := by exact_mod_cast hx
      simp only [hx,true_and]; rw [←neg_le_iff_add_nonneg,←sq_le_sq₀ z pos,neg_sq,rr']
      exact_mod_cast Iff.rfl
    · have hn : (x:ℝ)<0 := by exact_mod_cast (lt_of_not_ge hx)
      simp only [hx,false_and,false_iff]; linarith
private def canon (x y : ℤ) := ge0 (x-1) y && !ge0 (x-145) (y-12)
private lemma cand (x y : ℤ) :
    canon x y=true ↔ 1≤eval (point x y) ∧ eval (point x y)<eval unit.val := by
  rw [eu]
  simp only [canon,Bool.and_eq_true,Bool.not_eq_true',←Bool.not_eq_true,signTest,not_le,ev,point]
  push_cast; constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
private def norms : Finset ℤ := {1,2,4,8,9,16,18,23,25,32,36,41,46,49}
private def rep (n : ℤ) (i : Bool) : A := if n=23 then (if i then point 133 11 else point 13 1)
  else (if i then point 121 10 else point 25 2)
private def goodXY (x y : ℤ) :=
  let n := |N (point x y)|
  (0<n → n<50 → n ∈ norms) ∧ ((n=23 ∨ n=41) → N (point x y)=n ∧ ∃ b,point x y=rep n b)
private instance decXY (x y : ℤ) : Decidable (goodXY x y) := by unfold goodXY; infer_instance
private lemma finiteCheck (i : Fin 343) (j : Fin 31) :
    canon ((i:ℤ)-171) ((j:ℤ)-15)=true → goodXY ((i:ℤ)-171) ((j:ℤ)-15) := by
  revert i j; decide +kernel
private lemma readBox {z : A} (Nsmall : |N z| < 50) (lo : 1 ≤ eval z)
    (hi : eval z < eval unit.val) :
    goodXY z.re z.im := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := box z Nsmall lo hi
  let i : Fin 343 := ⟨(z.re+171).toNat,by omega⟩; let j : Fin 31 := ⟨(z.im+15).toNat,by omega⟩
  have E := finiteCheck i j
  rw [show (i:ℤ)-171=z.re by dsimp [i]; omega,show (j:ℤ)-15=z.im by dsimp [j]; omega] at E
  exact E ((cand ..).mpr ⟨lo,hi⟩)


private lemma spectrum (n : ℤ) (pos : 0 < n) (bound : n < 50) :
    (∃ z : A,|N z| = n) ↔ n ∈ norms := by
  constructor
  · rintro ⟨z,rfl⟩; obtain ⟨b,k,lo,hi⟩ := adjust z (abs_pos.mp pos)
    have e := nsigned b k z; have h := readBox (z:=signed b k z) (e.symm ▸ bound) lo hi
    exact e ▸ h.1 (e.symm ▸ pos) (e.symm ▸ bound)
  · intro H; let i : Fin 50 := ⟨n.toNat,by omega⟩
    have e : (i:ℤ)=n := Int.toNat_of_nonneg pos.le
    have cert : ∀ k : Fin 50,(k:ℤ) ∈ norms →
        ∃ a : Fin 151,∃ b : Fin 13,|N (point a b)|=k := by decide +kernel
    obtain ⟨a,b,h⟩ := cert i (e.symm ▸ H); exact ⟨_,h.trans e⟩
private lemma cans {n : ℤ} (hn : n = 23 ∨ n = 41) (i : Bool) :
    1≤eval (rep n i) ∧ eval (rep n i)<eval unit.val ∧ N (rep n i)=n := by
  have h : canon (rep n i).re (rep n i).im=true ∧ N (rep n i)=n := by
    rcases hn with rfl|rfl <;> cases i <;> decide +kernel
  exact ⟨((cand ..).mp h.1).1,((cand ..).mp h.1).2,h.2⟩
private lemma orbit {n : ℤ} (hn : n = 23 ∨ n = 41) (z : A) (h : |N z| = n) :
    N z=n ∧ ∃! i,related z (rep n i) := by
  have p : 0<n := by omega
  obtain ⟨b,k,lo,hi⟩ := adjust z (abs_pos.mp (h ▸ p))
  let w := signed b k z; have ne : N w=N z := nsigned ..
  have en : |N w|=n := by rw [ne,h]
  have C := readBox (z:=w) (by rw [en]; omega) lo hi
  change goodXY w.re w.im at C; have c := C.2 (en.symm ▸ hn)
  change N w=|N w| ∧ ∃ i,w=rep |N w| i at c; rw [en] at c
  obtain ⟨sgn,i,I⟩ := c; refine ⟨ne ▸ sgn,i,⟨b,k,I⟩,?_⟩
  rintro j ⟨d,l,J⟩
  have E (d : Bool) (l : ℤ) (j : Bool) (eq : signed d l z=rep n j) :
      eval unit.val^l*|eval z|=eval (rep n j) := by
    have v := congrArg (fun t : A => |eval t|) eq
    rw [abs_of_nonneg ((by norm_num : (0:ℝ)≤1).trans (cans hn j).1)] at v
    cases d <;> simpa [signed,epow,abs_mul,abs_of_pos (zpow_pos (zero_lt_one.trans gt) l)] using v
  have e := E _ _ _ I; have f := E _ _ _ J
  have mono (u v : ℤ) (a c : Bool) (eu : eval unit.val^u*|eval z|=eval (rep n a))
      (ev : eval unit.val^v*|eval z|=eval (rep n c)) : ¬u<v := by
    intro uv; have p := (zpow_right_strictMono₀ gt).monotone (show u+1≤v by omega)
    have q := mul_le_mul_of_nonneg_right p (abs_nonneg (eval z))
    rw [ev,zpow_add_one₀ (zero_lt_one.trans gt).ne'] at q
    have eq : eval unit.val^u*eval unit.val*|eval z|=eval unit.val*eval (rep n a) := by
      rw [←eu]; ring
    rw [eq] at q
    have hE : eval unit.val≤eval unit.val*eval (rep n a) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (cans hn a).1 (zero_lt_one.trans gt).le
    exact (cans hn c).2.1.not_ge (hE.trans q)
  have lk : l=k := by have := mono _ _ _ _ e f; have := mono _ _ _ _ f e; omega
  rw [lk] at f; have eq := f.symm.trans e
  rcases hn with rfl|rfl <;> cases i <;> cases j <;>
    first | rfl | (norm_num [ev,point,rep] at eq; linarith [low])
local instance irr : Fact (∀ r : ℚ,r^2≠146+0*r) :=
  ⟨fun x h => (by decide +kernel : ¬IsSquare (146:ℕ))
    (Rat.isSquare_natCast_iff.mp ⟨x,by simpa [sq,eq_comm] using h⟩)⟩
local instance field146 : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance
private lemma integers (z : K) : z ∈ integralClosure ℤ K ↔ ∃ x y : ℤ,z=⟨x,y⟩ := by
  let w : K := ⟨0,1⟩; have hw : w^2=(146:ℤ) := by ext <;> norm_num [w,sq]
  have sf : Squarefree (146:ℤ) := by rw [←Int.squarefree_natAbs]; decide +kernel
  rw [NumberField.mem_integralClosure_iff_of_sq_eq (QuadraticAlgebra.finrank_eq_two ..)
    hw sf (by decide)]
  simp only [show (146:ℤ)%4≠1 by decide,ite_false]
  apply exists_congr; intro a
  apply exists_congr; intro b
  have e : (a:K)+b*w=(⟨a,b⟩:K) := by ext <;> simp [w]
  rw [e]

end NormOneFortySix

open NormOneFortySix in
/-- **Small absolute norms and unit orbits in the real quadratic field of radicand 146.**
Write an algebraic integer as x+y√146. Its positive absolute norms below fifty are exactly
1, 2, 4, 8, 9, 16, 18, 23, 25, 32, 36, 41, 46 and 49. At 23 and 41 all the norms have positive
sign. Up to multiplication by a sign and any integer power of 145+12√146 there are precisely
two orbits at each value: their coordinate pairs are (13,1) and (133,11) at 23, (25,2) and
(121,10) at 41.

Source: Franz Lemmermeyer, *Small Norms in Quadratic Fields*, [Propositions 2 and 5, pp. 2–3](https://arxiv.org/pdf/1310.6608#page=3).
The list and the orbit representatives specialize the reduction to 146=12²+2. -/
public theorem small_absolute_norms_and_unit_orbits_in_the_real_quadratic_field_of_radicand_146 :
    let K := QuadraticAlgebra ℚ (146:ℚ) 0
    let A := QuadraticAlgebra ℤ (146:ℤ) 0
    let norm (z : A) := z.re^2-146*z.im^2
    let rep (n : ℤ) (i : Bool) : A := if n=23 then (if i then ⟨133,11⟩ else ⟨13,1⟩)
      else (if i then ⟨121,10⟩ else ⟨25,2⟩)
    (∀ z : K,z ∈ integralClosure ℤ K ↔ ∃ a b : ℤ,z=⟨a,b⟩) ∧
    (∀ n : ℤ,0<n → n<50 → ((∃ z : A,|norm z|=n) ↔
      n ∈ ({1,2,4,8,9,16,18,23,25,32,36,41,46,49}:Finset ℤ))) ∧
    (∀ n : ℤ,n=23 ∨ n=41 → (∀ i,norm (rep n i)=n) ∧ ∀ z : A, |norm z|=n → norm z=n ∧
      ∃! i,∃ (b : Bool) (k : ℤ),(if b then (-1:A) else 1)*(↑(unit^k):A)*z=rep n i) :=
  ⟨integers,spectrum,fun _ hn => ⟨fun i => (cans hn i).2.2,orbit hn⟩⟩

end MetaMathlibExt
