/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

namespace InformationTheory

/-- **Two explicit functions exchange order at a unique cutoff.** For $m=n+4\ge4$ and
$0<u<1$ put $\mathrm{med}=3(1-u^{2m})(u^{2m-1}+u^{3m})$ and
$\mathrm{fast}=2(1-u^{3m})(u^{2m-1}+u^{2m})$. For some unique $c_m$ strictly between $1/2$ and
one, $\mathrm{fast}>\mathrm{med}$ exactly for $u>c_m$ and $\mathrm{fast}<\mathrm{med}$ exactly
for $u<c_m$. The cutoffs strictly decrease as $m$ increases.

Read with three independent exponential clocks of rates proportional to $2m-1,2m,3m$, $u$ the
unit-rate survival at the span from the first finish to the last, and the middle finish marked as
the fastest or the second-fastest clock, these are the two marked span densities up to common
factors, so the observed span reverses the two posterior ranks; the theorem proves the stated
comparison of the two functions, not this derivation of the densities.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.19, p. 178, considers observations sorted by their values.
Proved here: the unique span cutoff and its ordering across the indicated family of races.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem clock_middle_span_reversal :
    let med:=fun (n : ℕ) (u : ℝ)=>let m:=n+4
      3*(1-(u^m)^2)*(u^(2*m-1)+(u^m)^3)
    let fast:=fun (n : ℕ) (u : ℝ)=>let m:=n+4
      2*(1-(u^m)^3)*(u^(2*m-1)+(u^m)^2)
    ∃ c : ℕ → ℝ, StrictAnti c ∧ ∀ n,c n∈Set.Ioo (1/2:ℝ) 1 ∧ ∀ u∈Set.Ioo (0:ℝ) 1,
      (fast n u=med n u ↔ u=c n) ∧ (med n u<fast n u ↔ c n<u) ∧
      (fast n u<med n u ↔ u<c n) := by
  intro med fast
  let G : ℕ → ℝ → ℝ:=fun n u=>(2-u)*∑ j∈Finset.range (n+4),u^j
  have base u : G 0 u=2+u+u^2-u^3+(2-u)*u^3 := by
    dsimp only [G]; norm_num [Finset.sum_range_succ]; ring
  have step n u : G (n+1) u=G n u+(2-u)*u^(n+4) := by
    change (2-u)*∑ j∈Finset.range ((n+4)+1),u^j=_; rw [Finset.sum_range_succ]; dsimp only [G]; ring
  have inc (j : ℕ) (x y : ℝ) (px : 0≤x) (xy : x≤y) (uy : y≤1) : (2-x)*x^(j+1)≤(2-y)*y^(j+1) := by
    have q : x*(2-x)≤y*(2-y) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr xy) (show 0≤2-x-y by linarith)]
    have p:=mul_le_mul (pow_le_pow_left₀ px xy j) q (mul_nonneg px (by linarith))
      (pow_nonneg (px.trans xy) j)
    simpa only [pow_succ] using (show (2-x)*(x^j*x)≤(2-y)*(y^j*y) by linarith only [p])
  have mono n : StrictMonoOn (G n) (Set.Icc (0:ℝ) 1) := by
    induction n with
    | zero =>
      intro x hx y hy h; rw [base,base]; have inc3:=inc 2 x y hx.1 h.le hy.2
      have pp : 0<1-x*y := by nlinarith only [mul_nonneg hx.1 (sub_nonneg.mpr hy.2),h,hy.2]
      have k:=mul_pos (sub_pos.mpr h) (show 0<1-x*y+x*(1-x)+y*(1-y) by
        linarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2),mul_nonneg hy.1 (sub_nonneg.mpr hy.2)])
      change (2-x)*x^3 ≤ (2-y)*y^3 at inc3
      exact add_lt_add_of_lt_of_le (by nlinarith only [k]) inc3
    | succ n ih =>
      intro x hx y hy h; rw [step,step]; exact add_lt_add_of_lt_of_le (ih hx hy h)
        (inc (n+3) x y hx.1 h.le hy.2)
  have fac n u : (1-u)*(G n u-3)=2*u-1-(2-u)*u^(n+4) := by
    have k:=geom_sum_mul u (n+4); dsimp only [G]; linear_combination -(2-u)*k
  have cuts n : ∃ c∈Set.Ioo (1/2:ℝ) 1,G n c=3 := by
    have lh:=fac n (1/2); have p : 0<(1/2:ℝ)^(n+4) := by positivity
    have small : G n (1/2)<3 := by linarith only [lh,p]
    have gh : G n 1= (n:ℝ)+4 := by simp [G]; ring
    have large : 3<G n 1 := by rw [gh]; linarith [Nat.cast_nonneg (α:=ℝ) n]
    have co : Continuous (G n) := by dsimp only [G]; fun_prop
    obtain ⟨c,h,z⟩:=intermediate_value_Icc (by norm_num : (1/2:ℝ)≤1) co.continuousOn
      (show (3:ℝ)∈Set.Icc (G n (1/2)) (G n 1) from ⟨small.le,large.le⟩)
    refine ⟨c,⟨lt_of_le_of_ne h.1 ?_,lt_of_le_of_ne h.2 ?_⟩,z⟩ <;> rintro rfl <;> linarith
  choose c cb ce using cuts
  have ubox n : c n∈Set.Icc (0:ℝ) 1 := ⟨by linarith [(cb n).1],(cb n).2.le⟩
  refine ⟨c,strictAnti_nat_of_succ_lt (fun n=>?_),?_⟩
  · apply (mono (n+1)).lt_iff_lt (ubox _) (ubox _) |>.mp
    rw [ce,step,ce]; have p : 0<(2-c n)*(c n)^(n+4) := by
      apply mul_pos (by linarith [(cb n).2]); exact pow_pos (by linarith [(cb n).1]) _
    linarith
  · intro n; refine ⟨cb n,?_⟩; intro u hu
    let m:=n+4; let z:=u^m; let t:=u^(2*m-1)
    have e : z^2=t*u := by dsimp only [t,z]; rw [←pow_mul,←pow_succ]; congr 1; dsimp [m]; omega
    have iz : z<1 := pow_lt_one₀ hu.1.le hu.2 (by dsimp [m]; omega)
    have p : 0<(1-z)^2*t*(1-u) := mul_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr iz))
      (pow_pos hu.1 _)) (sub_pos.mpr hu.2)
    have id : fast n u-med n u=(1-z)^2*t*(1-u)*(G n u-3) := by
      change 2*(1-z^3)*(t+z^2)-3*(1-z^2)*(t+z^3)=_
      have g:=fac n u; change _=2*u-1-(2-u)*z at g
      linear_combination (1-z)^2*(2+z)*e-(1-z)^2*t*g
    have rel:=mono n; have box:=Set.Ioo_subset_Icc_self hu
    have h0:=rel.lt_iff_lt box (ubox n); have h1:=rel.lt_iff_lt (ubox n) box
    have h2:=rel.eq_iff_eq box (ubox n); rw [ce] at h0 h1 h2
    constructor
    · rw [←sub_eq_zero,id,mul_eq_zero]; simp [p.ne',sub_eq_zero,h2]
    · constructor
      · rw [←sub_pos,id,mul_pos_iff_of_pos_left p,sub_pos,h1]
      · rw [←sub_neg,id]; rw [←h0]; constructor
        · intro h; by_contra! h'; linarith [mul_nonneg p.le (sub_nonneg.mpr h')]
        · exact fun h=>mul_neg_of_pos_of_neg p (sub_neg.mpr h)

end InformationTheory
