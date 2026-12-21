/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.GaussianPosteriorIdentification
import Mathlib.Tactic

/-! # Local Gaussian prior identification: parameter recovery and its limits -/

noncomputable section
open MeasureTheory ProbabilityTheory ProbabilityTheory.GaussianDenoising Real Filter Set
open scoped ENNReal NNReal Topology
namespace MathlibExtTest.Probability.GaussianPosteriorIdentification

-- The intercept matters: with noise variance 3, slope 1/2 and intercept 2 force N(4,3),
-- even if the observations where the mean matches merely accumulate at 7.
example (P : Measure ℝ) [IsProbabilityMeasure P] :
    (∃ᶠ x in 𝓝[≠] (7 : ℝ), gaussianPosteriorMean P 3 x = (1 / 2) * x + 2) ↔
      P = gaussianReal 4 3 := by
  convert frequently_posteriorMean_affine_iff P 3 7 (1 / 2) 2 using 1; norm_num

-- The identity denoiser is impossible, not merely the limit of a formula with a zero denominator.
example (P : Measure ℝ) [IsProbabilityMeasure P] (y : ℝ) :
    ∀ᶠ x in 𝓝[≠] y, gaussianPosteriorMean P 1 x ≠ x := by
  apply not_frequently.1
  simpa using (show ¬ ∃ᶠ x in 𝓝[≠] y, gaussianPosteriorMean P 1 x = 1 * x + 0 by
    rw [frequently_posteriorMean_affine_iff]; simp)

-- A single value is NOT a Taylor series: at zero, the centered point mass and standard
-- Gaussian have the same estimate but their derivatives (and posterior variances) differ.
example : gaussianPosteriorMean (gaussianReal 0 0) 1 0 =
        gaussianPosteriorMean (gaussianReal 0 1) 1 0 ∧
    iteratedDeriv 2 (cgf id (gaussianLocationPosterior (gaussianReal 0 0) 1 0)) 0 ≠
      iteratedDeriv 2 (cgf id (gaussianLocationPosterior (gaussianReal 0 1) 1 0)) 0 := by
  have calcMean (A : ℝ≥0) : gaussianPosteriorMean (gaussianReal 0 A) 1 =
      fun x ↦ (A : ℝ) / (A + 1) * x := funext fun x ↦ by
    simpa using gaussianPosteriorMean_gaussianReal A (v := 1) x
  have variance (A : ℝ≥0) : iteratedDeriv 2 (cgf id (gaussianLocationPosterior
      (gaussianReal 0 A) 1 0)) 0 = (A : ℝ) / (A + 1) := by
    rw [posterior_cumulant (n := 1), calcMean, iteratedDeriv_one]
    simp
  constructor
  · rw [calcMean, calcMean]; simp
  · rw [variance, variance]; norm_num

-- Known noise variance is essential. Scaling BOTH the signal and noise variances by two
-- keeps the whole mean curve but changes the prior, not just its representation.
example : gaussianPosteriorMean (gaussianReal 0 1) 1 = gaussianPosteriorMean (gaussianReal 0 2) 2 ∧
    gaussianReal 0 1 ≠ gaussianReal 0 2 := by
  constructor
  · funext x; rw [gaussianPosteriorMean_gaussianReal, gaussianPosteriorMean_gaussianReal]; norm_num
  · intro e; have t := congrArg (fun μ : Measure ℝ ↦ variance id μ) e
    simp only [variance_id_gaussianReal] at t; norm_num at t

-- Doubling any probability prior changes its mass but not a single posterior mean.
example (P : Measure ℝ) [IsProbabilityMeasure P] (v : ℝ≥0) [NeZero v] :
    gaussianPosteriorMean ((2 : ℝ≥0∞) • P) v = gaussianPosteriorMean P v ∧
      (2 : ℝ≥0∞) • P ≠ P := by
  constructor
  · funext y
    simp only [gaussianPosteriorMean, gaussianMixtureDensity, integral_smul_measure, smul_eq_mul]
    norm_num [mul_div_mul_left]
  · intro h
    have hm := congrArg (fun Q : Measure ℝ ↦ Q univ) h
    simp at hm

end MathlibExtTest.Probability.GaussianPosteriorIdentification
