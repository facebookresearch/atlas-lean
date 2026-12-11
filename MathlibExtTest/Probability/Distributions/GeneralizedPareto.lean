/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.GeneralizedPareto
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Distributions.Exponential
import MathlibExt.Probability.ThresholdExcess

/-! # Threshold excesses for a bounded generalized Pareto law -/

open Real ProbabilityTheory
open WantedExt.Probability.GeneralizedPareto

private noncomputable abbrev gp (ξ β : ℝ) (h : 0 < β) := generalizedParetoDistributionFunction ξ β h

-- Shape -2, scale 8: the endpoint is 4. Given an exceedance of 3, subtracting 3
-- gives the same shape with scale 2 and endpoint 1, including at and beyond the endpoint.
private lemma threshold_tail (y : ℝ) (hy : 0 ≤ y) :
    let G := (gp (-2) 8 (by norm_num)).val
    let H := (gp (-2) 2 (by norm_num)).val
    1 - G 3 = 1 / 2 ∧ (1 - G (3 + y)) / (1 - G 3) = 1 - H y := by
  intro G H
  have g := (gp (-2) 8 (by norm_num)).property
  have h := (gp (-2) 2 (by norm_num)).property
  have h3 : 1 - G 3 = 1 / 2 := by
    rw [show G 3 = _ from g.2.2.2.2.1 3 (by norm_num) (by norm_num) (by norm_num)]
    norm_num [← Real.sqrt_eq_rpow]
  refine ⟨h3, ?_⟩; rw [h3]
  by_cases he : y < 1
  · rw [show G (3 + y) = _ from g.2.2.2.2.1 _ (by linarith) (by norm_num) (by linarith),
      show H y = _ from h.2.2.2.2.1 _ hy (by norm_num) (by linarith)]
    norm_num only [neg_div_neg_eq, one_div, sub_sub_cancel]
    rw [show 1 + -2 * (3 + y) / 8 = (1 / 4) * (1 + -2 * y / 2) by ring]
    change ((1 / 4 : ℝ) * (1 + -2 * y / 2)) ^ (1 / 2 : ℝ) / (1 / 2) =
      (1 + -2 * y / 2) ^ (1 / 2 : ℝ)
    rw [Real.mul_rpow (show (0 : ℝ) ≤ 1 / 4 by norm_num)
        (show 0 ≤ 1 + -2 * y / 2 by linarith)]
    norm_num [← Real.sqrt_eq_rpow]
  · rw [show G (3 + y) = 1 from g.2.2.2.2.2 _ (by norm_num) (by linarith),
      show H y = 1 from h.2.2.2.2.2 _ (by norm_num) (by linarith)]
    norm_num

-- The same example as a conditional law, also for negative excesses and at the endpoint.
example (y : ℝ) :
    let G := (gp (-2) 8 (by norm_num)).val
    let H := (gp (-2) 2 (by norm_num)).val
    (cond G.measure (Set.Ioi 3) {x : ℝ | x - 3 ≤ y}).toReal = H y := by
  intro G H
  have h3 : 1 - G 3 = 1 / 2 := (threshold_tail 0 le_rfl).1
  rw [MathlibExt.Probability.ThresholdExcess.thresholdExcessCdf G (gp (-2) 8 (by norm_num)).2.1
    3 (by linarith) y]
  split_ifs with hy
  · exact ((gp (-2) 2 (by norm_num)).2.2.2.1 y hy).symm
  · have h : (1 - G (3 + y)) / (1 - G 3) = 1 - H y := (threshold_tail y (le_of_not_gt hy)).2
    rw [h3] at h ⊢
    linarith

-- Shape zero uses the exponential rate reciprocal to the scale, at every point of the real line.
example (β : ℝ) (hβ : 0 < β) : (gp 0 β hβ).val = cdf (expMeasure β⁻¹) := by
  ext y
  rw [cdf_expMeasure_eq (inv_pos.mpr hβ)]
  split_ifs with hy
  · simpa [div_eq_mul_inv, mul_comm] using (gp 0 β hβ).2.2.2.2.1 y hy rfl
  · exact (gp 0 β hβ).2.2.2.1 y (lt_of_not_ge hy)

-- The exponential branch has median log 2 at unit scale. At shape one it is the scale itself.
example (β : ℝ) (hβ : 0 < β) : (gp 0 1 (by norm_num)).val (log 2) = 1 / 2 ∧
    (gp 1 β hβ).val β = 1 / 2 := by
  constructor
  · rw [(gp 0 1 (by norm_num)).property.2.2.2.1 _ (log_nonneg (by norm_num)) rfl]
    rw [div_one, exp_neg, exp_log (by norm_num)]; norm_num
  · rw [(gp 1 β hβ).property.2.2.2.2.1 _ hβ.le (by norm_num) (by simp [hβ.ne'])]
    norm_num [hβ.ne']
