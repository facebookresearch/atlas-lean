/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.NegativeBinomialMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Real

namespace MathlibExtTest.Probability.Distributions.NegativeBinomialMeasure

/-- With size `1` and mean `1` the law is geometric: `P(0) = 1 / 2` and `P(1) = 1 / 4`. -/
example :
    (negBinomialMeasure 1 1).real {0} = 1 / 2 ∧ (negBinomialMeasure 1 1).real {1} = 1 / 4 := by
  rw [negBinomialMeasure_real_singleton one_pos zero_le_one,
    negBinomialMeasure_real_singleton one_pos zero_le_one]
  constructor <;> norm_num [negBinomialReal]

/-- The masses are those of `negBinomialReal`: `NB(2, 2)` has `P(0) = P(1) = 1 / 4`. -/
example : negBinomialMeasure 2 2 {0} = ENNReal.ofReal (1 / 4) ∧
    negBinomialMeasure 2 2 {1} = ENNReal.ofReal (1 / 4) := by
  simp only [negBinomialMeasure_singleton]
  refine ⟨?_, ?_⟩ <;> congr 1 <;>
    norm_num [negBinomialReal, ascPochhammer_one, show (2 : ℝ) = (2 : ℕ) by norm_num,
      Real.rpow_natCast]

/-- At size `2` and mean `0` every count `k ≠ 0` has mass `0`. -/
example (k : ℕ) (hk : k ≠ 0) : negBinomialMeasure 2 0 {k} = 0 := by
  simp [negBinomialReal_mean_zero two_pos, hk]

/-- `NB(2, 3)` is a probability measure with mean `3`. -/
example : IsProbabilityMeasure (negBinomialMeasure 2 3) ∧
    ∫ k, (k : ℝ) ∂negBinomialMeasure 2 3 = 3 :=
  ⟨isProbabilityMeasure_negBinomialMeasure two_pos (by norm_num),
    integral_negBinomialMeasure two_pos (by norm_num)⟩

/-- Outside the parameter domain a negative value of the formula is read as mass `0`: at `θ = 1`,
`μ = -1/2`, `NB(1; θ, μ) = 2 · (-1) = -2`. -/
example : negBinomialReal 1 (-1 / 2) 1 = -2 ∧ negBinomialMeasure 1 (-1 / 2) {1} = 0 := by
  have h : negBinomialReal 1 (-1 / 2) 1 = -2 := by norm_num [negBinomialReal]
  refine ⟨h, ?_⟩
  rw [negBinomialMeasure_singleton, h, ENNReal.ofReal_eq_zero]
  norm_num

-- At fractional inverse dispersion 1/2 and NB mean 3/2, the gamma formula holds for each count.
private theorem fractionalSizeGamma (k : ℕ) : (negBinomialMeasure (1 / 2) (3 / 2)).real {k} =
    Gamma (1 / 2 + k) / (Gamma (k + 1) * Gamma (1 / 2)) *
      ((1 / 2) / (1 / 2 + 3 / 2)) ^ (1 / 2 : ℝ) * ((3 / 2) / (1 / 2 + 3 / 2)) ^ k :=
  negBinomialMeasure_real_singleton_eq_gamma (by norm_num) (by norm_num) k

-- Squared counts are integrable under NB(size 2, mean 3), with second moment 33/2.
private theorem secondMoment : Integrable (fun k : ℕ => (k : ℝ) ^ 2) (negBinomialMeasure 2 3) ∧
    (∫ k : ℕ, (k : ℝ) ^ 2 ∂negBinomialMeasure 2 3) = 33 / 2 := by
  have h := integrable_and_integral_negBinomialMeasure_of_hasSum (by norm_num : 0 < (2 : ℝ))
    (by norm_num : 0 ≤ (3 : ℝ)) (fun k : ℕ => sq_nonneg (k : ℝ))
    (hasSum_sq_negBinomialReal (by norm_num) (by norm_num))
  convert h using 2
  norm_num

end MathlibExtTest.Probability.Distributions.NegativeBinomialMeasure
