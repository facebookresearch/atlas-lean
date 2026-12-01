/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.WeightedGaussianObservation

/-! # Probability, mean and variance of a Gaussian location posterior -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MathlibExtTest.WeightedGaussianObservation

/-- A point prior gives a probability measure even when the observation differs from the atom. -/
theorem point_probability : IsProbabilityMeasure (gaussianLocationPosterior (Measure.dirac 7) 4 3) :=
  inferInstance

/-- At observation 3 and variance 4 the location remains 7, with variance zero. -/
theorem point_moments : (∫ x, x ∂gaussianLocationPosterior (Measure.dirac 7) 4 3) = 7 ∧
    Var[id; gaussianLocationPosterior (Measure.dirac 7) 4 3] = 0 := by
  have h := (gaussianPDFReal_pos 7 4 3 (by norm_num)).ne'
  simp [integral_gaussianLocationPosterior_id, variance_gaussianLocationPosterior,
    gaussianPosteriorMean, gaussianPosteriorSecondMoment, gaussianMixtureDensity, h]

/-- The improved second-moment result applies to a prior with unbounded support. Here the
normal-normal posterior shrinks observation 6 to 2 under prior variance 2 and noise variance 4. -/
theorem gaussian_prior : MemLp (id : ℝ → ℝ) 2 (gaussianLocationPosterior (gaussianReal 0 2) 4 6) ∧
    (∫ x, x ∂gaussianLocationPosterior (gaussianReal 0 2) 4 6) = 2 := by
  refine ⟨memLp_id_gaussianLocationPosterior _ _ _, ?_⟩
  rw [integral_gaussianLocationPosterior_id, gaussianPosteriorMean_gaussianReal]
  norm_num

/-- Zero prior mass gives zero kernel mass and zero integral of one, not a probability law. -/
theorem zero_placement : gaussianMixtureDensity 0 4 3 = 0 ∧
    (∫ _x, (1 : ℝ) ∂gaussianLocationPosterior 0 4 3) = 0 := by
  simp [gaussianMixtureDensity, gaussianLocationPosterior]

end MathlibExtTest.WeightedGaussianObservation
