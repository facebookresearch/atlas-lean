/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationStructure.HammingExchangeability.Blocks

/-! # Large-feature conditional permutation limits -/

open Domains.Biology.PopulationStructure.HammingExchangeability
open MeasureTheory Filter
open scoped NNReal Topology

@[expose] public section

namespace WantedExt.Biology.HammingExchangeability

/-- Weak convergence of real probability laws, tested on bounded continuous functions.
This does not require a CDF comparison at atoms of the limiting law.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, Theorem 2.2](https://arxiv.org/abs/2109.15261v3). -/
def WeakLimit (μ : ℕ → Measure ℝ) (ν : Measure ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
    Tendsto (fun p => ∫ x, f x ∂μ p) atTop (𝓝 (∫ x, f x ∂ν))

/-- At fixed sample size and growing feature count, convergent conditional covariance
weights give the weak two-chi-square limit. Feature count is `p+1`; the set of rows
is fixed throughout. A zero weight is allowed, including a fully degenerate limit.
At `N=3` the zero-degree interaction component makes no contribution.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, Theorem 2.2](https://arxiv.org/abs/2109.15261v3). -/
theorem_wanted large_feature_limit (N : ℕ) (hN : 3 ≤ N) (X : ∀ p : ℕ, Array N (p + 1))
    (a b : ℝ≥0)
    (ha : Tendsto (fun p => vertexWeight N (featureCovariance (X p))) atTop (𝓝 (a : ℝ)))
    (hb : Tendsto (fun p => interactionWeight (featureCovariance (X p))) atTop (𝓝 (b : ℝ))) :
    WeakLimit (fun p => permutationLaw (X p)) (chiSquareMixture N a b)

/-- Covariance-matched Berry–Esseen approximation on the centered unordered-pair space
when both component eigenvalues are at least `η > 0`. The constant depends only on
`N` and `η`. The discrepancy is CDF distance, not total variation.

Source: Martin Raič, [arXiv:1802.06475v4, Theorem 1.1 and equation (1.2)](https://arxiv.org/abs/1802.06475v4), [DOI 10.3150/18-BEJ1072](https://doi.org/10.3150/18-BEJ1072).

Aw, Spence and Song's Theorem 5.1 motivates the CDF comparison but compares to a limiting
law. This finite-row result is derived from Raič's convex-set bound for independent,
not necessarily identically distributed, centered vectors with identity total covariance.
Write `m = choose(N,2)`. On the centered space of dimension `m-1`, whiten the `P` column
summands, scaled by `1/sqrt(P)`, using the actual covariance `Σ_P`. The unscaled column
norms are at most `sqrt(m)` and the whitening operator norm is at most `1/sqrt(η)`.
Their whitened third absolute moments sum to at most `(m/η)^(3/2)/sqrt(P)`. Apply the
bound to the ellipsoid `‖Σ_P^(1/2) z‖² ≤ m*t`. A comparison to the limiting mixture also
needs a bound between the Gaussian mixtures, for example from quantitative weight control. -/
theorem_wanted matched_covariance_rate (N : ℕ) (hN : 4 ≤ N) (X : ∀ p : ℕ, Array N (p + 1))
    (η : ℝ) (hη : 0 < η)
    (hcov : ∀ᶠ p in atTop, η ≤ vertexWeight N (featureCovariance (X p)) ∧
      η ≤ interactionWeight (featureCovariance (X p))) :
    ∃ C > 0, ∀ᶠ p in atTop, ∀ t ≥ 0,
      cdfGap (permutationLaw (X p)) (chiSquareMixture N
        (vertexWeight N (featureCovariance (X p)))
        (interactionWeight (featureCovariance (X p)))) t ≤ C / Real.sqrt (p + 1)

/-- Derived block approximation: finite limiting covariance weights and a Lindeberg
condition on the centered block vectors give the corresponding squared-Gaussian limit.
Increasing the number of independent blocks alone is insufficient.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, §4.1 and Theorem 2.2](https://arxiv.org/abs/2109.15261v3).

This is a derived triangular-array CLT for the centered vectors under independent
block permutations, followed by the squared norm. The citation supplies the block
resampling setup and the chi-square form; this is not a restatement of the supplement. -/
theorem_wanted block_limit_lindeberg (N : ℕ) (hN : 4 ≤ N) (B : ℕ → Blocks N)
    (hT : Tendsto (fun p => (B p).total) atTop atTop)
    (hB : Tendsto (fun p => (B p).size) atTop atTop) (a b : ℝ≥0)
    (ha : Tendsto (fun p => vertexWeight N (blockCovariance (B p))) atTop (𝓝 (a : ℝ)))
    (hb : Tendsto (fun p => interactionWeight (blockCovariance (B p))) atTop (𝓝 (b : ℝ)))
    (hL : ∀ ε > 0, Tendsto (fun p => blockLindeberg (B p) ε) atTop (𝓝 0)) :
    WeakLimit (fun p => blockLaw (B p)) (chiSquareMixture N a b)

end WantedExt.Biology.HammingExchangeability
