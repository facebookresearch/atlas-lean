/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.BayesABPriors

/-!
# Tests for the BayesA and BayesB marker-effect priors

* With `π = 0` the variance prior is the scaled inverse chi-square law (BayesA).
* The variance conditional: the conjugate slab when `π = 0`, the atom at zero for zero effects
  when `π > 0`.
* The isotropic segment Gaussian is a probability measure, and normalization leaves a
  probability measure unchanged.
* With zero genotype codes the genomic response is the intercept plus the residual.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathlibExt.Biology.StatisticalGenetics.BayesABPriors
open scoped BigOperators NNReal

namespace DomainsTest.Biology.StatisticalGenetics.BayesABPriors

/-- With no spike weight, the variance prior is the scaled inverse chi-square law. -/
example (ν s2 : ℝ) : variancePrior ν s2 0 = scaledInverseChiSquare ν s2 := by
  simp [variancePrior]

/-- With no spike weight, the variance conditional is the conjugate slab. -/
example (d : ℕ) (ν s2 : ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    varianceUpdate d ν s2 0 g =
      scaledInverseChiSquare (ν + d) ((ν * s2 + ∑ k, g k ^ 2) / (ν + d)) := by
  simp [varianceUpdate]

/-- With positive spike weight, zero effects give the atom at zero. -/
example (d : ℕ) (ν s2 π : ℝ) (hπ : 0 < π) :
    varianceUpdate d ν s2 π 0 = Measure.dirac 0 := by
  simp [varianceUpdate, hπ]

/-- The isotropic segment Gaussian is a probability measure. -/
example (d : ℕ) (v : ℝ) : IsProbabilityMeasure (segmentGaussian d v) := by
  unfold segmentGaussian
  infer_instance

/-- Normalization leaves a probability measure unchanged. -/
example (P : Measure ℝ) [IsProbabilityMeasure P] :
    MathlibExt.Biology.StatisticalGenetics.BayesABPriors.normalize P = P := by
  simp [MathlibExt.Biology.StatisticalGenetics.BayesABPriors.normalize]

/-- With zero genotype codes, the response is the intercept plus the residual. -/
example (m n : ℕ) (d : Fin m → ℕ) (μ : ℝ)
    (z : ((j : Fin m) → ℝ × EuclideanSpace ℝ (Fin (d j))) × (Fin n → ℝ)) (i : Fin n) :
    genomicResponse m n d μ (fun _ _ _ => 0) z i = μ + z.2 i := by
  simp [genomicResponse]

end DomainsTest.Biology.StatisticalGenetics.BayesABPriors
