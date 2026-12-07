/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import PhyslibExt.Numerical.ValidationConfidenceInterval

/-! Tests for the estimate, the closed endpoints, and reflection of the validation interval. -/

namespace PhyslibExt.ValidationConfidenceInterval

open MathlibExt.Probability.ContinuousDistributions (studentTInterval)
open MathlibExt.Probability.FiniteProbability
  (sampleMean sampleMean_eq_sum_div sampleVarUnbiased sampleVarUnbiased_eq_sum_div)

private def observations (i : ℕ) (_ : Unit) : ℝ := if i = 0 then 1 else 3

private def measurements : Fin 2 → ℝ := fun i => observations i ()

private theorem mean_eq : sampleMean measurements = 2 := by
  norm_num [measurements, observations, sampleMean_eq_sum_div, Fin.sum_univ_two]

private theorem variance_eq : sampleVarUnbiased measurements = 2 := by
  rw [sampleVarUnbiased_eq_sum_div, mean_eq, Fintype.card_fin]
  norm_num [Fin.sum_univ_two, measurements, observations]

-- Prediction 5 and measured mean 2 give an estimated error of +3, not -3.
example : validationErrorEstimate 5 measurements = 3 := by
  norm_num [validationErrorEstimate, mean_eq]

-- With critical value 1 the Bessel-corrected sample has half-width 1.
private theorem interval_eq : validationInterval 5 measurements 1 = Set.Icc 2 4 := by
  have hs : Real.sqrt (2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  norm_num [validationInterval, validationErrorEstimate, mean_eq, variance_eq, div_self hs]

-- Both reflected endpoints are included, but a point beyond the upper endpoint is not.
example : (2 : ℝ) ∈ validationInterval 5 measurements 1 := by
  rw [interval_eq]
  norm_num

example : (4 : ℝ) ∈ validationInterval 5 measurements 1 := by
  rw [interval_eq]
  norm_num

example : (5 : ℝ) ∉ validationInterval 5 measurements 1 := by
  rw [interval_eq]
  norm_num

-- The observed mean interval contains 1, the reflection of the upper error endpoint 4.
example : (1 : ℝ) ∈ studentTInterval observations 2 1 () := by
  have h : 5 - (1 : ℝ) ∈ validationInterval 5 measurements 1 := by rw [interval_eq]; norm_num
  exact (sub_mem_validationInterval_iff 5 observations 2 () 1 1).mp h

end PhyslibExt.ValidationConfidenceInterval
