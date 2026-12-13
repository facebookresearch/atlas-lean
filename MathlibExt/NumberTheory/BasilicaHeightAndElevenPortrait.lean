/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.Preperiodic
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

namespace MetaMathlibExt
namespace Basilica
open Function Filter
open scoped Topology
/-- The map z ↦ z²−1. -/
@[expose] public def f {R : Type*} [Ring R] (x : R) := x^2-1
/-- Maximum of the absolute numerator and positive denominator. -/
@[expose] public def H (x : ℚ) := max x.num.natAbs x.den
private lemma den (x : ℚ) : (f x).den=x.den^2 := by unfold f; rw [Rat.sub_ofNat_den,Rat.den_pow]
private lemma num (x : ℚ) : (f x).num=x.num^2-(x.den:ℤ)^2 := by
  have h := Rat.num_div_den (f x); rw [den] at h
  have nd : (x.den:ℚ)≠0 := by exact_mod_cast x.den_nz
  have e : ((f x).num:ℚ)=(x.num:ℚ)^2-(x.den:ℚ)^2 := by
    rw [Nat.cast_pow,div_eq_iff (pow_ne_zero _ nd)] at h; rw [h]; unfold f
    have r := (div_eq_iff nd).mp (Rat.num_div_den x); rw [r]; ring
  exact_mod_cast e
private lemma denIter (n : ℕ) (x : ℚ) : (f^[n] x).den=x.den^(2^n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply',den,ih,←pow_mul,pow_succ]
private lemma hb (x : ℚ) : H x^2≤2*H (f x) ∧ H (f x)≤H x^2 := by
  have minus : ((f x).num.natAbs:ℤ)=|x.num^2-(x.den:ℤ)^2| := by rw [Int.natCast_natAbs,num]
  have ab : ((x.num.natAbs:ℤ))^2=x.num^2 := by rw [Int.natCast_natAbs,sq_abs]
  have e : (H (f x):ℤ)=max |x.num^2-(x.den:ℤ)^2| ((x.den:ℤ)^2) := by
    simp only [H,Nat.cast_max,minus,den,Nat.cast_pow]
  have e' : (H x:ℤ)=max |x.num| (x.den:ℤ) := by simp [H]
  have bound : (H x:ℤ)^2≤2*(H (f x):ℤ) ∧ (H (f x):ℤ)≤(H x:ℤ)^2 := by
    rw [e,e']; let a := x.num; let b : ℤ := x.den
    have h1 : (max |a| b)^2 = max (a^2) (b^2) := by
      have bp : 0≤b := by dsimp [b]; positivity
      rcases le_total |a| b with hi|hi
      · rw [max_eq_right hi,max_eq_right (by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg a) hi 2)]
      · rw [max_eq_left hi,sq_abs,max_eq_left (by simpa [sq_abs] using pow_le_pow_left₀ bp hi 2)]
    change (max |a| b)^2≤2*max |a^2-b^2| (b^2) ∧ max |a^2-b^2| (b^2)≤(max |a| b)^2
    rw [h1]; have z := le_abs_self (a^2-b^2)
    have hA := le_max_left |a^2-b^2| (b^2); have hB := le_max_right |a^2-b^2| (b^2)
    constructor
    · apply max_le <;> linarith [sq_nonneg b,abs_nonneg (a^2-b^2)]
    · refine max_le (abs_le.mpr ⟨?_,?_⟩) (le_max_right ..)
      · linarith [le_max_right (a^2) (b^2),sq_nonneg a]
      · linarith [le_max_left (a^2) (b^2),sq_nonneg b]
  exact_mod_cast bound
/-- Normalized logarithmic height of the nth iterate. -/
public noncomputable def approx (x : ℚ) (n : ℕ) := Real.log (H (f^[n] x))/(2:ℝ)^n
/-- The canonical height for the quadratic basilica map. -/
public noncomputable def canonical (x : ℚ) := ⨅ n, approx x n
private lemma pos (x : ℚ) : 0<H x := lt_of_lt_of_le x.den_pos (le_max_right ..)
private lemma succBounds (x : ℚ) (n : ℕ) : approx x (n+1)≤approx x n ∧
    approx x n-Real.log 2/(2:ℝ)^(n+1)≤approx x (n+1) := by
  let y := f^[n] x; have a := (hb y).1; have b := (hb y).2
  have py : (0:ℝ)<H y := by exact_mod_cast pos y
  have pz : (0:ℝ)<H (f y) := by exact_mod_cast pos (f y)
  have low := Real.log_le_log (pow_pos py 2) (by exact_mod_cast a : (H y:ℝ)^2≤2*H (f y))
  have high := Real.log_le_log pz (by exact_mod_cast b : (H (f y):ℝ)≤(H y:ℝ)^2)
  rw [Real.log_mul (by norm_num) pz.ne',Real.log_pow] at low; rw [Real.log_pow] at high
  simp only [approx,iterate_succ_apply',pow_succ]; dsimp only [y] at high low
  norm_num at low high; constructor <;> field_simp <;> linarith
private lemma nonneg (x : ℚ) (n : ℕ) : 0≤approx x n :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (pos _))) (by positivity)
private lemma limit (x : ℚ) : Tendsto (approx x) atTop (𝓝 (canonical x)) :=
  tendsto_atTop_ciInf (antitone_nat_of_succ_le (fun n => (succBounds x n).1))
    ⟨0,by rintro _ ⟨n,rfl⟩; exact nonneg _ _⟩
private lemma interval (x : ℚ) (n : ℕ) : 0≤approx x n-canonical x ∧
    approx x n-canonical x≤Real.log 2/(2:ℝ)^n := by
  have anti := antitone_nat_of_succ_le (fun k => (succBounds x k).1)
  have mono : Monotone (fun k => approx x k-Real.log 2/(2:ℝ)^k) :=
      monotone_nat_of_le_succ fun k => by
    have e := (succBounds x k).2; rw [pow_succ] at e ⊢; change _≤_ ; field_simp at e ⊢; linarith
  have tends : Tendsto (fun k : ℕ => (Real.log 2)/(2:ℝ)^k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have l : Tendsto (fun k => approx x k-Real.log 2/(2:ℝ)^k) atTop (𝓝 (canonical x)) := by
    simpa using (limit x).sub tends
  have le : approx x n-Real.log 2/(2:ℝ)^n≤canonical x :=
    le_of_tendsto_of_tendsto tendsto_const_nhds l
      (Filter.eventually_atTop.mpr ⟨n,fun j hj => mono hj⟩)
  exact ⟨sub_nonneg.mpr (ciInf_le ⟨0,by rintro _ ⟨k,rfl⟩; exact nonneg _ _⟩ n),by linarith⟩
private lemma functional (x : ℚ) : canonical (f x)=2*canonical x := by
  have e (n : ℕ) : approx (f x) n=2*approx x (n+1) := by
    simp only [approx,iterate_succ_apply,pow_succ]; ring
  apply tendsto_nhds_unique (limit (f x))
  rw [show approx (f x)=(fun n => 2*approx x (n+1)) from funext e]
  exact tendsto_const_nhds.mul ((limit x).comp (tendsto_add_atTop_nat 1))
private lemma along (x : ℚ) (n : ℕ) : canonical (f^[n] x)=2^n*canonical x := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply',functional,ih,pow_succ]; ring
private lemma zeroOfPre {x : ℚ} (h : IsPreperiodicPt f x) : canonical x=0 := by
  obtain ⟨i,j,lt,e⟩ := isPreperiodicPt_iff_exists_eq_iterate.mp h
  have eq := congrArg canonical e; rw [along,along] at eq
  have ne : (2:ℝ)^i≠2^j := (pow_right_strictMono₀ (by norm_num : (1:ℝ)<2) lt).ne
  exact (mul_eq_zero.mp (show ((2:ℝ)^i-2^j)*canonical x=0 by linear_combination eq)).resolve_left
    (sub_ne_zero.mpr ne)
private lemma denBound (x : ℚ) : Real.log x.den≤canonical x := by
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds (limit x); intro n
  have h := le_max_right (f^[n] x).num.natAbs (f^[n] x).den
  change _≤H (f^[n] x) at h; rw [denIter] at h
  have pos : (0:ℝ)<x.den := by exact_mod_cast x.den_pos
  have hh := Real.log_le_log (pow_pos pos (2^n)) (by exact_mod_cast h : (x.den:ℝ)^(2^n)≤H (f^[n] x))
  rw [Real.log_pow,Nat.cast_pow,Nat.cast_ofNat] at hh
  exact (le_div_iff₀ (by positivity)).mpr (by linarith)
private lemma small {x : ℚ} (z : canonical x = 0) : x = -1 ∨ x = 0 ∨ x = 1 := by
  have den1 : x.den=1 := by
    by_contra! bad; have gt : 1<x.den := by have p := x.den_pos; omega
    have h := Real.log_pos (by exact_mod_cast gt : (1:ℝ)<x.den); have b := denBound x; linarith
  have height (y : ℚ) (zero : canonical y=0) : H y≤2 := by
    have h := (interval y 0).2
    simp only [approx,Function.iterate_zero_apply,pow_zero,div_one,zero,sub_zero] at h
    exact_mod_cast (Real.log_le_log_iff (by exact_mod_cast pos y) (by norm_num)).mp h
  have hi := height x z; have bound : x.num.natAbs≤2 := le_trans (le_max_left ..) hi
  have xb : x=(x.num:ℚ) := by have eq := Rat.num_div_den x; simpa [den1] using eq.symm
  have e := congrArg f xb; have y : canonical (f x)=0 := by rw [functional,z,mul_zero]
  have cap := height (f x) y; rw [e] at cap; change H (f ((x.num:ℤ):ℚ))≤2 at cap
  generalize x.num=a at xb cap bound
  have low : -2≤a := by omega
  have up : a≤2 := by omega
  interval_cases a <;> first | (exfalso; exact (by decide +kernel : ¬(_ ≤ 2)) cap) |
    (simp_all [H, f])
private lemma pre (x : ℚ) (h : x = -1 ∨ x = 0 ∨ x = 1) : IsPreperiodicPt f x := by
  rw [isPreperiodicPt_iff_exists_eq_iterate]; rcases h with rfl|rfl|rfl
  · exact ⟨0,2,by decide,by decide +kernel⟩
  · exact ⟨0,2,by decide,by decide +kernel⟩
  · exact ⟨1,3,by decide,by decide +kernel⟩

/-- Exact time to the cycle and length of the cycle after reduction at eleven. -/
@[expose] public def profile (x : ZMod 11) : ℕ × ℕ :=
  (![ (0,2),(1,2),(2,1),(1,1),(0,1),(3,1),(3,1),(1,1),(0,1),(2,1),(0,2) ] : Fin 11 → ℕ × ℕ) x
private lemma eleven (x : ZMod 11) :
    let (a,b) := profile x
    0<b ∧ f^[a+b] x=f^[a] x ∧ Function.Injective (fun j : Fin (a+b) => f^[j.val] x) := by
  revert x; decide +kernel
end Basilica
open Basilica Function Filter
open scoped Topology

/-- **Heights, denominators and specialization for the basilica polynomial.**
For f(x)=x²−1, write a rational x=a/b in lowest terms with b>0. The reduced denominator of
fⁿ(x) is b^(2ⁿ). Set H(x)=max(|a|,b) and h(x)=log H(x). Then H(x)²/2≤H(f(x))≤H(x)².
The quantities 2⁻ⁿh(fⁿ(x)) decrease to the canonical height ĥ(x), and at every n their
error lies between zero and 2⁻ⁿlog 2. Also ĥ(f(x))=2ĥ(x) and ĥ(x)≥log b. At x=2,
f³(2)=63 gives log(63/2)/8≤ĥ(2)≤log(63)/8. The affine rational points of height zero are
exactly the preperiodic points −1,0,1; the cycle is −1↔0, and 1 maps to 0.
In 𝔽₁₁ the fixed points are 4 and 8, and 0↔10 is the only other cycle. The remaining
arrows are 1→0, 7→4, 3→8, 2→3, 9→3, 5→2 and 6→2. Thus reduction can make a rational
wandering point periodic; for instance 4 is fixed modulo 11.

Source: J. H. Silverman, *Lecture Notes on Arithmetic Dynamics*, Arizona Winter School 2010,
[§1, Examples 1–2, p. 3](https://swc-math.github.io/aws/2010/2010SilvermanNotes.pdf#page=3)
and [§5.2, Theorem 17, pp. 13–14](https://swc-math.github.io/aws/2010/2010SilvermanNotes.pdf#page=14).
The explicit height error is deduced for this map. -/
public theorem heights_denominators_and_specialization_for_the_basilica_polynomial :
    (∀ x : ℚ,(f x).num=x.num^2-(x.den:ℤ)^2 ∧ (∀ n,(f^[n] x).den=x.den^(2^n)) ∧
      H x^2≤2*H (f x) ∧ H (f x)≤H x^2 ∧ Antitone (approx x) ∧
      Tendsto (approx x) atTop (𝓝 (canonical x)) ∧
      (∀ n,0≤approx x n-canonical x ∧ approx x n-canonical x≤Real.log 2/(2:ℝ)^n) ∧
      Real.log x.den≤canonical x ∧ canonical (f x)=2*canonical x ∧
      (canonical x=0 ↔ IsPreperiodicPt f x) ∧ (IsPreperiodicPt f x ↔ x= -1 ∨ x=0 ∨ x=1)) ∧
    f^[3] (2:ℚ)=63 ∧ Real.log (63/2)/8≤canonical 2 ∧ canonical 2≤Real.log 63/8 ∧
    (∀ x : ZMod 11,let (a,b) := profile x
      0<b ∧ f^[a+b] x=f^[a] x ∧ Function.Injective (fun j : Fin (a+b) => f^[j.val] x)) ∧
    (∀ x : ZMod 11,f x=(![10,0,3,8,4,2,2,4,8,3,0]: Fin 11 → ZMod 11) x) := by
  refine ⟨?_,by decide +kernel,?_,?_,eleven,by intro x; fin_cases x <;> decide +kernel⟩
  · intro x; exact ⟨num x,fun n => denIter n x,(hb x).1,(hb x).2,
      antitone_nat_of_succ_le (fun n => (succBounds x n).1),limit x,interval x,denBound x,
      functional x,⟨fun h => pre x (small h),zeroOfPre⟩,⟨fun h => small (zeroOfPre h),pre x⟩⟩
  all_goals
    obtain ⟨l,u⟩ := interval 2 3
    have e : approx 2 3=Real.log 63/8 := by
      change Real.log (H (f^[3] (2:ℚ)))/2^3=_; rw [show H (f^[3] (2:ℚ))=63 by decide +kernel]
      norm_num
    rw [e] at l u; norm_num [Real.log_div]; linarith
end MetaMathlibExt
