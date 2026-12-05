/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.ChiSquareCriticalValue

/-!
# Tests for chi-square critical values

* `chiSquareCriticalValue` unfolds to the `(1 - α)`-quantile of `χ²_p` for every `p`, and is `0`
  at the levels `α = 0` and `α = 1` (quantile convention outside `(0, 1)`).
* Directly from Mathlib's exponential cumulative distribution function, the upper `25%` critical
  value of `χ²₂` is at most `2 log 4`, while it is not at most `2 log (4/3)`, the lower `25%`
  quantile: the definition uses the upper tail.
* The size `α` of the test, the exponential form of `χ²₂`, and the tabulated values `5.99` and
  `9.21` with two degrees of freedom.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real

namespace MathlibExtTest.Probability.Distributions.ChiSquareCriticalValue

/-- The critical value with four degrees of freedom unfolds to the quantile of `χ²₄`. -/
example (α : ℝ) : chiSquareCriticalValue 4 α = cdfQuantile (chiSquareMeasure 4) (1 - α) := rfl

/-- At `α = 1/4` the quantile level is `3/4`. -/
example : chiSquareCriticalValue 2 (1 / 4) = cdfQuantile (chiSquareMeasure 2) (3 / 4) := by
  rw [chiSquareCriticalValue]
  norm_num

/-- Quantile convention: level `α = 0` gives the value `0`. -/
example : chiSquareCriticalValue 2 0 = 0 := by
  simp [chiSquareCriticalValue, cdfQuantile]

/-- Quantile convention: level `α = 1` gives the value `0`. -/
example : chiSquareCriticalValue 3 1 = 0 := by
  simp [chiSquareCriticalValue, cdfQuantile]

/-- The cumulative distribution function of `χ²₂` from Mathlib's exponential law, at `x ≥ 0`. -/
lemma cdf_two_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    cdf (chiSquareMeasure 2) x = 1 - exp (-(1 / 2 * x)) := by
  have h : chiSquareMeasure 2 = expMeasure (1 / 2) := by
    rw [chiSquareMeasure, expMeasure]
    norm_num
  rw [h, cdf_expMeasure_eq (by norm_num : (0 : ℝ) < 1 / 2)]
  simp [hx]

/-- The upper `25%` critical value of `χ²₂` is at most `2 log 4`. -/
example : chiSquareCriticalValue 2 (1 / 4) ≤ 2 * log 4 := by
  rw [chiSquareCriticalValue, cdfQuantile_le_iff _ ⟨by norm_num, by norm_num⟩,
    cdf_two_of_nonneg (by positivity)]
  have : exp (-(1 / 2 * (2 * log 4))) = 1 / 4 := by
    rw [show -(1 / 2 * (2 * log 4)) = -log 4 by ring, exp_neg, exp_log (by norm_num)]
    norm_num
  linarith

/-- The upper `25%` critical value of `χ²₂` exceeds `2 log (4/3)`, the lower `25%` quantile. -/
example : ¬ chiSquareCriticalValue 2 (1 / 4) ≤ 2 * log (4 / 3) := by
  rw [chiSquareCriticalValue, cdfQuantile_le_iff _ ⟨by norm_num, by norm_num⟩,
    cdf_two_of_nonneg (by positivity)]
  have : exp (-(1 / 2 * (2 * log (4 / 3)))) = 3 / 4 := by
    rw [show -(1 / 2 * (2 * log (4 / 3))) = -log (4 / 3) by ring, exp_neg,
      exp_log (by norm_num)]
    norm_num
  linarith

/-- Size of the test with two degrees of freedom at level `5%`. -/
example : chiSquareSurvival 2 (chiSquareCriticalValue 2 (5 / 100)) = ENNReal.ofReal (5 / 100) :=
  chiSquareSurvival_chiSquareCriticalValue (by norm_num) ⟨by norm_num, by norm_num⟩

/-- `χ²₂` beyond `2 log 4` has mass `1/4`. -/
example : chiSquareSurvival 2 (2 * log 4) = ENNReal.ofReal (1 / 4) := by
  rw [chiSquareSurvival_two (by positivity), show -(2 * log 4 / 2) = -log 4 by ring, exp_neg,
    exp_log (by norm_num)]
  norm_num

/-- The two-decimal critical values `5.99` and `9.21`. -/
example : 5.99 < chiSquareCriticalValue 2 (5 / 100) ∧ 9.21 < chiSquareCriticalValue 2 (1 / 100) :=
  ⟨chiSquareCriticalValue_two_five_percent.1, chiSquareCriticalValue_two_one_percent.1⟩

/-- The `1%` critical value exceeds the `5%` one. -/
example : chiSquareCriticalValue 2 (5 / 100) < chiSquareCriticalValue 2 (1 / 100) := by
  linarith [chiSquareCriticalValue_two_five_percent.2, chiSquareCriticalValue_two_one_percent.1]

end MathlibExtTest.Probability.Distributions.ChiSquareCriticalValue
