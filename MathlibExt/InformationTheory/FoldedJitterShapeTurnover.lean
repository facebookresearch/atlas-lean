/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace InformationTheory
open Real MeasureTheory Set

/-- **A scale-free folded-jitter moment turns around at an interior displacement.**
For the difference of two independent unit-uniform timing errors, add a displacement
$t$ between zero and one and discard the sign. Its mean magnitude is
$1/3+t^2-t^3/3$, and its second moment is $t^2+1/6$. Squaring the first moment and
dividing by the second removes any common time scale. Even on nonnegative shifts this
statistic is not monotone: it strictly decreases up to $(3-\sqrt{5})/4$ and strictly
increases from there to one. It has a unique minimum at that interior shift.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.20, p. 334 (independent uniform readings).
Proved here: folded triangular moments and the interior minimum of their scale-free ratio.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem folded_jitter_shape_turnover :
    let f := fun t : ℝ => 1/3+t^2-t^3/3; let g := fun t : ℝ => t^2+1/6
    let S := fun t : ℝ => (f t)^2/g t; let a := (3-sqrt 5)/4
    (∀ t∈Icc (0:ℝ) 1,(∫ u in (0:ℝ)..1,(1-u)*(|t+u|+|t-u|))=f t ∧
      (∫ u in (0:ℝ)..1,(1-u)*((t+u)^2+(t-u)^2))=g t) ∧ a∈Ioo (0:ℝ) 1 ∧
      StrictAntiOn S (Icc 0 a) ∧ StrictMonoOn S (Icc a 1) ∧
      ∀ t∈Icc (0:ℝ) 1,S a≤S t ∧ (S t=S a ↔ t=a) := by
  intro f g S a
  have poly (a b c d e h : ℝ) : (∫ x in a..b,c+d*x+e*x^2+h*x^3)=
      c*(b-a)+d*(b^2-a^2)/2+e*(b^3-a^3)/3+h*(b^4-a^4)/4 := by
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),intervalIntegral.integral_add
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      (by apply Continuous.intervalIntegrable; fun_prop),intervalIntegral.integral_const]
    simp_rw [intervalIntegral.integral_const_mul,integral_pow]
    rw [intervalIntegral.integral_const_mul,integral_id]; simp; ring
  have s5 := sq_sqrt (by norm_num : (0:ℝ)≤5); have z5 := sqrt_nonneg (5:ℝ)
  let b := (3+sqrt 5)/4
  have aa : a∈Ioo (0:ℝ) 1 := by dsimp only [a]; constructor <;> nlinarith only [s5,z5]
  have big : 1<b := by dsimp only [b]; nlinarith only [s5,z5]
  have gp t : 0<g t := by dsimp only [g]; nlinarith only [sq_nonneg t]
  have fp t (h : t∈Icc (0:ℝ) 1) : 0<f t := by
    dsimp only [f]; nlinarith only [sq_nonneg t,
      mul_nonneg (sq_nonneg t) (sub_nonneg.mpr h.2)]
  have derivative t : HasDerivAt S (f t*t^2*(4*(t-a)*(b-t))/(3*(g t)^2)) t := by
    have F : HasDerivAt f (2*t-t^2) t := by
      convert (((hasDerivAt_const t (1/3:ℝ)).add ((hasDerivAt_id t).pow 2)).sub
        (((hasDerivAt_id t).pow 3).div_const 3)) using 1 <;> first | rfl | simp
    have G : HasDerivAt g (2*t) t := by simpa [g] using ((hasDerivAt_id t).pow 2).add_const (1/6:ℝ)
    have factor : 4*(t-a)*(b-t)= -4*t^2+6*t-1 := by
      dsimp only [a,b]; linear_combination (1/4)*s5
    convert (F.pow 2).div G (gp _).ne' using 1
    rw [factor]; simp only [Pi.pow_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat]
    field_simp [(gp t).ne']; dsimp only [f,g]; ring
  have left : StrictAntiOn S (Icc 0 a) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t _ => (derivative t).continuousAt.continuousWithinAt)
    intro t ht; rw [interior_Icc] at ht; rw [(derivative t).deriv]
    have gg := gp t; have one := fp t ⟨ht.1.le,(ht.2.trans aa.2).le⟩; have z := sq_pos_of_pos ht.1
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos one z) (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr ht.2))
      (sub_pos.mpr ((ht.2.trans aa.2).trans big)))) (by positivity)
  have right : StrictMonoOn S (Icc a 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t _ => (derivative t).continuousAt.continuousWithinAt)
    intro t ht; rw [interior_Icc] at ht; rw [(derivative t).deriv]
    have pos := aa.1.trans ht.1; have lo := sub_pos.mpr ht.1
    have hi := sub_pos.mpr (ht.2.trans big)
    have ff := fp t ⟨pos.le,ht.2.le⟩; have gg := gp t; positivity
  refine ⟨?_,aa,left,right,?_⟩
  · intro t h; let u := fun x : ℝ => (1-x)*(|t+x|+|t-x|)
    have con : Continuous u := by dsimp only [u]; fun_prop
    have front : (∫ x in (0:ℝ)..t,u x)=2*t*(t-t^2/2) := by
      rw [intervalIntegral.integral_congr (g:=fun x => 2*t+(-2*t)*x+0*x^2+0*x^3) ?_,poly]
      · ring
      · intro x hx; rw [uIcc_of_le h.1] at hx; dsimp only [u]
        rw [abs_of_nonneg (add_nonneg h.1 hx.1),abs_of_nonneg (sub_nonneg.mpr hx.2)]; ring
    have back : (∫ x in t..1,u x)=1/3-t^2+2*t^3/3 := by
      rw [intervalIntegral.integral_congr (g:=fun x => 0+2*x+(-2)*x^2+0*x^3) ?_,poly]
      · ring
      · intro x hx; rw [uIcc_of_le h.2] at hx; dsimp only [u]
        rw [abs_of_nonneg (add_nonneg h.1 (h.1.trans hx.1)),
          abs_of_nonpos (sub_nonpos.mpr hx.1)]; ring
    constructor
    · change (∫ x in (0:ℝ)..1,u x)=_; rw [←intervalIntegral.integral_add_adjacent_intervals
        (con.intervalIntegrable 0 t) (con.intervalIntegrable t 1),front,back]; dsimp only [f]; ring
    · rw [intervalIntegral.integral_congr (g:=fun x => 2*t^2+(-2*t^2)*x+2*x^2+(-2)*x^3) ?_,poly]
      · dsimp only [g]; ring
      · intro _ _; ring
  · intro t h; rcases lt_trichotomy t a with lt|rfl|gt
    · have z := left ⟨h.1,lt.le⟩ ⟨aa.1.le,le_rfl⟩ lt; exact ⟨z.le,iff_of_false z.ne' lt.ne⟩
    · simp
    · have z := right ⟨le_rfl,aa.2.le⟩ ⟨gt.le,h.2⟩ gt; exact ⟨z.le,iff_of_false z.ne' gt.ne'⟩

end InformationTheory
