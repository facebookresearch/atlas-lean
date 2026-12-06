/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Distributions.WishartTrace
public import MathlibExt.Probability.Statistics.WishartEstimator

/-!
# Method-of-moments estimator for the effective number of markers in a Wishart matrix

For an `m × n` data matrix with independent centred Gaussian entries of variance `v`,
let `X = M Mᵀ` with eigenvalues `λ`, `L₁ = ∑ λ = tr X` and `L₂ = ∑ λ² = tr(X²)`.
The means of `L₁`, `L₂` and `2L₂ + L₁²` are the polynomials `mnv`, `mn(m+n+1)v²` and
`m(m+2)n(n+2)v²`. The eigenvalue dispersion `mL₂ − L₁²` is nonnegative, vanishes
exactly for scalar `X`, is zero for a single row or for zero entry variance, and is
strictly positive almost surely for positive variance with at least two rows. On the
positive-dispersion event the estimators `n̂ = (m+2)L₁²/(mL₂−L₁²)` and `σ̂² = L₁/(mn̂)`
are the unique solution with `n̂ > 0` of the two moment equations.

Sources: N. Patterson, A. L. Price and D. Reich, "Population Structure and
Eigenanalysis", PLOS Genetics 2 (2006), e190, Theorem 1 and Eqs. 23–26,
https://doi.org/10.1371/journal.pgen.0020190.
-/

@[expose] public section

namespace WantedExt.Biology.WishartEffectiveMarkersWanted

open MeasureTheory ProbabilityTheory.Wishart
open scoped NNReal

/-- **Method-of-moments estimator for the effective number of markers** (Patterson, Price
and Reich 2006, Theorem 1 and Eqs. 23–26): for the uncentred Wishart matrix `X = M Mᵀ`
of an `m × n` matrix with independent `N(0, v)` entries, the eigenvalue power sums
`L₁ = ∑ λ`, `L₂ = ∑ λ²` have the stated means; the dispersion `mL₂ − L₁²` is
nonnegative with the stated zero and almost-sure positivity cases; and on
`mL₂ > L₁²` the estimators `effectiveCount` and `fittedVariance` are the unique
solution with positive count of the two moment equations. -/
public theorem_wanted wishartEffectiveMarkers (m n : ℕ) (v : ℝ≥0) :
    (∀ M : Fin m → Fin n → ℝ,
      firstTrace M = ∑ i, (gram_posSemidef M).isHermitian.eigenvalues i ∧
      secondTrace M = ∑ i, (gram_posSemidef M).isHermitian.eigenvalues i ^ 2) ∧
    (∫ M, firstTrace M ∂matrixLaw m n v) = (m : ℝ) * n * v ∧
    (∫ M, secondTrace M ∂matrixLaw m n v)
      = (m : ℝ) * n * (m + n + 1) * (v : ℝ) ^ 2 ∧
    (∫ M, 2 * secondTrace M + firstTrace M ^ 2 ∂matrixLaw m n v)
      = (m : ℝ) * (m + 2) * n * (n + 2) * (v : ℝ) ^ 2 ∧
    (∀ M : Fin m → Fin n → ℝ,
      0 ≤ dispersion M ∧ (dispersion M = 0 ↔ ∃ c : ℝ, gram M = c • 1)) ∧
    (m = 1 → ∀ M : Fin m → Fin n → ℝ, dispersion M = 0) ∧
    (v = 0 → ∀ᵐ M ∂matrixLaw m n v, M = 0 ∧ dispersion M = 0) ∧
    (0 < v → 2 ≤ m → 0 < n → ∀ᵐ M ∂matrixLaw m n v, 0 < dispersion M) ∧
    ∀ M : Fin m → Fin n → ℝ, 0 < dispersion M →
      0 < firstTrace M ∧ 0 < effectiveCount M ∧ 0 < fittedVariance M ∧
      ∀ r u : ℝ, (0 < r ∧ firstTrace M = m * r * u ∧
        2 * secondTrace M + firstTrace M ^ 2
          = (m : ℝ) * (m + 2) * r * (r + 2) * u ^ 2) ↔
        r = effectiveCount M ∧ u = fittedVariance M

end WantedExt.Biology.WishartEffectiveMarkersWanted
