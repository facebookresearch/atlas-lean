/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Probability.Distributions.ExponentialRatio

/-! # Tests for ratios of independent exponential coordinates -/

open MeasureTheory ProbabilityTheory Set

-- Use the product probability space, not an assumption that the ratio is Beta.
example : HasLaw (fun x : Fin 3 → ℝ ↦ x 0 / (x 0 + ∑ j : Fin 2, x j.succ))
    (betaMeasure 1 2) (Measure.pi fun _ : Fin 3 ↦ expMeasure 1) := by
  let := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  have h := hasLaw_exponential_ratio (i := 2) (by decide) (V := fun j (x : Fin 3 → ℝ) ↦ x j)
    (fun j ↦ measurable_pi_apply j)
    (fun j ↦ (measurePreserving_eval (fun _ : Fin 3 ↦ expMeasure 1) j).hasLaw)
    (iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id))
  simpa using h

-- With no other coordinates, the CDF below one is zero, not the CDF of a Beta(1,0) law.
example : (Measure.pi fun _ : Fin 1 ↦ expMeasure 1).real
    {x : Fin 1 → ℝ | x 0 / x 0 ≤ 1 / 2} = 0 := by
  let := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  simpa using exponential_ratio_cdf (i := 0) (V := fun j (x : Fin 1 → ℝ) ↦ x j)
    (fun j ↦ measurable_pi_apply j)
    (fun j ↦ (measurePreserving_eval (fun _ : Fin 1 ↦ expMeasure 1) j).hasLaw)
    (iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id))
    (show (1 / 2 : ℝ) ∈ Ico 0 1 by constructor <;> norm_num)

example : (betaMeasure 1 2).real (Iic (1 / 2)) = 3 / 4 := by
  have h := betaMeasure_one_nat_Iic (i := 2) (by decide)
    (show (1 / 2 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
  norm_num at h ⊢
  exact h
