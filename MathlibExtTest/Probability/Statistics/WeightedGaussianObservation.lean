/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.WeightedGaussianObservation

/-! # Boundary checks for a normalized displacement law -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MathlibExtTest.WeightedGaussianObservation

/-- A point placement remains a point mass for nonunit variance and nonzero displacement. -/
theorem point_mean : (∫ x, x ∂weightedGaussianObservation (Measure.dirac 7) 11 4 8) = 7 := by
  rw [integral_weightedGaussianObservation, shiftedGaussianMass, gaussianMixtureDensity]
  simp only [integral_dirac]
  rw [gaussianPDFReal_reflected_location]
  exact mul_div_cancel_right₀ _ (gaussianPDFReal_pos _ _ _ (by norm_num)).ne'

/-- The derivative correction for the point placement is nonzero; its sign depends on using
`μ - d`, not `μ + d`. -/
theorem point_score : deriv (shiftedGaussianMass (Measure.dirac 7) 11 4) 8 =
    -gaussianPDFReal 11 4 15 := by
  rw [(hasDerivAt_shiftedGaussianMass _ _ _ _).deriv, integral_dirac]
  norm_num

/-- With zero placement mass, both the normalizer and the integral of one vanish. The
unrestricted weighted-integral identity still holds but does not define a probability law. -/
theorem zero_placement : shiftedGaussianMass 0 11 4 8 = 0 ∧
    (∫ _x, (1 : ℝ) ∂weightedGaussianObservation 0 11 4 8) = 0 := by
  simp [shiftedGaussianMass, gaussianMixtureDensity, weightedGaussianObservation]

end MathlibExtTest.WeightedGaussianObservation
