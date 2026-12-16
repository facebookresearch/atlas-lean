/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace InformationTheory
open MeasureTheory

/-- **Equal spacing minimizes the chance of any reversal among three jittered packets.**
Three successive transmissions have independent unit-uniform delays. The first and second
nominal gaps are $a,b\in[0,1]$. Condition on the middle delay $u$: the adjacent-reversal
probabilities are $(1-a-u)_+$ and $(u-b)_+$. Their joint probability is $(1-a-b)_+^3/6$.
For a fixed total gap the joint correction is constant. Unequal spacing increases the chance
of at least one reversal by exactly $(a-b)^2/4$ over equal spacing with the same total gap.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.20, p. 334 (independent uniform coordinates).
Proved here: consecutive arrival reversals and the exact cost of unequal transmission gaps.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem jittered_packet_reorder_spacing (a b : ℝ) (ha : a ∈ Set.Icc 0 1)
    (hb : b ∈ Set.Icc 0 1) :
    let J := fun x y : ℝ => ∫ u in y..max y (1-x), (1-x-u)*(u-y)
    let A := fun x : ℝ => ∫ u in (0:ℝ)..1-x, 1-x-u
    let B := fun y : ℝ => ∫ u in y..1, u-y
    let P := fun x y => A x+B y-J x y
    J a b=(max 0 (1-a-b))^3/6 ∧ A a=(1-a)^2/2 ∧ B b=(1-b)^2/2 ∧
      P a b-P ((a+b)/2) ((a+b)/2)=(a-b)^2/4 ∧
      (P a b=P ((a+b)/2) ((a+b)/2) ↔ a=b) ∧
      (J a b=0 ↔ 1≤a+b) ∧ (a<1 → b<1 → J a b<A a*B b) := by
  intro J A B P
  have joint x y : J x y=(max 0 (1-x-y))^3/6 := by
    dsimp only [J]; by_cases e : y≤1-x
    · rw [max_eq_right e,max_eq_right (by linarith only [e])]
      have row u : (1-x-u)*(u-y)=(-y*(1-x))+((1-x)+y)*u-u^2 := by ring
      simp_rw [row]
      rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),intervalIntegral.integral_add
        (continuous_const.intervalIntegrable _ _)
        (by apply Continuous.intervalIntegrable; fun_prop),
        intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id,
        integral_pow]
      simp; ring
    · rw [max_eq_left (le_of_not_ge e),max_eq_left (by linarith only [lt_of_not_ge e])]; simp
  have first x : A x=(1-x)^2/2 := by
    dsimp only [A]; rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const,integral_id]
    simp; ring
  have last y : B y=(1-y)^2/2 := by
    dsimp only [B]
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const,integral_id]
    simp; ring
  have gap : P a b-P ((a+b)/2) ((a+b)/2)=(a-b)^2/4 := by
    dsimp only [P]; simp_rw [first,last,joint]; rw [show 1-(a+b)/2-(a+b)/2=1-a-b by ring]; ring
  refine ⟨joint _ _,first _,last _,gap,?_,?_,?_⟩
  · constructor
    · intro eq; rw [eq,sub_self] at gap; nlinarith only [gap,sq_nonneg (a-b)]
    · rintro rfl; rw [show (a+a)/2=a by ring]
  · rw [joint]
    simp only [div_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff,
      sup_eq_left, tsub_le_iff_right, zero_add, or_false]
    constructor <;> intro z <;> linarith
  · intro au bu; rw [joint,first,last]
    by_cases e : 0≤1-a-b
    · rw [max_eq_right e]; have prod : 1-a-b≤(1-a)*(1-b) := by nlinarith only [mul_nonneg ha.1 hb.1]
      have cap : 1-a-b≤1 := by linarith only [ha.1,hb.1]
      have sq := (sq_le_sq₀ e (mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2))).mpr prod
      have cube := mul_le_mul_of_nonneg_left cap (sq_nonneg (1-a-b))
      nlinarith only [sq,cube,
        mul_pos (sq_pos_of_pos (sub_pos.mpr au)) (sq_pos_of_pos (sub_pos.mpr bu))]
    · rw [max_eq_left (le_of_not_ge e)]; have pos := mul_pos (sq_pos_of_pos (sub_pos.mpr au))
        (sq_pos_of_pos (sub_pos.mpr bu)); nlinarith only [pos]

end InformationTheory
