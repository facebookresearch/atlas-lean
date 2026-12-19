/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Threshold cost of posterior pooling

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.7(1), p. 206; §6.1.1, Definition 6.2, p. 169. Vadhan asks how well a hidden value
can be guessed from an observation. The cost-sensitive pooling regret and its maximum are proved
here.
-/

@[expose] public section
namespace MathlibExt.Probability.WorstThresholdPoolingLoss
open Finset
variable {I : Type*} [Fintype I]

/-- **Binary decision loss at a fixed threshold.** If the positive-label posterior
is $z$, the two actions cost $(1-t)z$ and $t(1-z)$. Use the cheaper action. For posteriors
and thresholds in the unit interval both costs are nonnegative.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.7(1), p. 206; §6.1.1, Definition 6.2, p. 169. Vadhan relates prediction to
conditional probabilities. These asymmetric decision costs are specified here. -/
def cost (t z : ℝ) := min ((1-t)*z) (t*(1-z))

/-- **Worst threshold for pooling a positive-mass observation class.** In a finite
class of fine observations, let $w_i$ be nonnegative masses with positive total and
$z_i$ their positive-label posterior probabilities. The cost increase from pooling is
nonnegative at every threshold, and the mean posterior is a worst threshold. The maximum
is half the weighted absolute deviation about that mean. It is zero exactly when every
positive-mass observation has that mean posterior. No claim of a unique worst threshold
is made if the class has only one supported posterior.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.7(1), p. 206; §6.1.1, Definition 6.2, p. 169. Vadhan asks for optimal guessing
probabilities from observed values. The worst cost-sensitive threshold for pooling a class is
proved here. -/
theorem worst (w z : I → ℝ) (nn : ∀ i, 0 ≤ w i) (bounds : ∀ i, z i ∈ Set.Icc (0 : ℝ) 1)
    (pos : 0 < ∑ i, w i) :
    let W := ∑ i,w i; let m := (∑ i,w i*z i)/W
    let gap := fun t ↦ W*cost t m-∑ i,w i*cost t (z i)
    m ∈ Set.Icc (0:ℝ) 1 ∧ (∀ t,0 ≤ gap t ∧ gap t ≤ gap m) ∧
      gap m=(∑ i,w i*|z i-m|)/2 ∧ (gap m=0 ↔ ∀ i,0<w i → z i=m) := by
  intro W m gap
  have mean : W*m=∑ i,w i*z i := by dsimp [m]; field_simp [show W ≠ 0 from pos.ne']
  have unit : m ∈ Set.Icc (0:ℝ) 1 := by
    constructor
    · exact div_nonneg (sum_nonneg (fun i _ ↦ mul_nonneg (nn _) (bounds i).1)) pos.le
    · apply (div_le_one pos).mpr
      exact sum_le_sum fun i _ ↦ mul_le_of_le_one_right (nn _) (bounds i).2
  let above := fun t ↦ ∑ i,w i*max (z i-t) 0
  let below := fun t ↦ ∑ i,w i*max (t-z i) 0
  have balance t : above t-below t=W*(m-t) := by
    dsimp [above,below]; rw [← sum_sub_distrib]
    have cell i : w i*max (z i-t) 0-w i*max (t-z i) 0=w i*z i-w i*t := by
      by_cases h : t ≤ z i
      · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]; ring
      · have g := (le_of_not_ge h)
        rw [max_eq_right (sub_nonpos.mpr g),max_eq_left (sub_nonneg.mpr g)]; ring
    simp_rw [cell,sum_sub_distrib,← sum_mul]; dsimp [W] at *; rw [mul_sub,mean]
  have formula t : gap t=above t-W*max (m-t) 0 := by
    have val y : cost t y=(1-t)*y-max (y-t) 0 := by
      dsimp [cost]; rw [min_def,max_def]; split_ifs <;> linarith
    dsimp only [gap,above]; simp_rw [val,mul_sub,sum_sub_distrib]
    have pt i : w i*((1-t)*z i)=(1-t)*(w i*z i) := by ring
    simp_rw [pt,← mul_sum]; rw [← mean]; ring
  have atMean : gap m=above m := by simp [formula]
  have same : above m=below m := by linarith [balance m]
  have ge t : 0 ≤ above t := sum_nonneg fun i _ ↦ mul_nonneg (nn _) (le_max_right ..)
  have ge' t : 0 ≤ below t := sum_nonneg fun i _ ↦ mul_nonneg (nn _) (le_max_right ..)
  have range t : 0 ≤ gap t ∧ gap t ≤ gap m := by
    rw [atMean,formula]; by_cases h : m≤t
    · rw [max_eq_right (sub_nonpos.mpr h),mul_zero,sub_zero]
      refine ⟨ge _,sum_le_sum ?_⟩; intro i _
      exact mul_le_mul_of_nonneg_left (max_le_max_right _ (by linarith)) (nn _)
    · have le := (lt_of_not_ge h).le; rw [max_eq_left (sub_nonneg.mpr le),← balance]
      rw [sub_sub_cancel,same]; refine ⟨ge' _,sum_le_sum ?_⟩
      intro i _; apply mul_le_mul_of_nonneg_left _ (nn _); exact max_le_max_right _ (by linarith)
  have absSum : (∑ i,w i*|z i-m|)=above m+below m := by
    dsimp [above,below]; rw [← sum_add_distrib]; apply sum_congr rfl; intro i _
    by_cases h : m ≤ z i
    · rw [abs_of_nonneg (sub_nonneg.mpr h),max_eq_left (sub_nonneg.mpr h),
        max_eq_right (sub_nonpos.mpr h)]; ring
    · have g := le_of_not_ge h
      rw [abs_of_nonpos (sub_nonpos.mpr g),max_eq_right (sub_nonpos.mpr g),
        max_eq_left (sub_nonneg.mpr g)]; ring
  have exactGap : gap m=(∑ i,w i*|z i-m|)/2 := by linarith [atMean,same,absSum]
  refine ⟨unit,range,exactGap,⟨?_,?_⟩⟩
  · intro zero i pi; have zz : (∑ j,w j*|z j-m|)=0 := by linarith
    have h := (sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ mul_nonneg (nn j) (abs_nonneg (z j-m)))).mp zz i (mem_univ _)
    exact sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp h).resolve_left pi.ne'))
  · intro flat; rw [exactGap]; have cell i : w i*|z i-m|=0 := by
      by_cases h : w i=0; · rw [h,zero_mul]
      simp [flat i (lt_of_le_of_ne (nn i) (Ne.symm h))]
    simp_rw [cell,sum_const_zero,zero_div]

end MathlibExt.Probability.WorstThresholdPoolingLoss
