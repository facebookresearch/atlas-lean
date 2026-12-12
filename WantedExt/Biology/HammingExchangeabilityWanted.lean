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

/-- Covariance-matched Berry–Esseen approximation when both eigenvalues on the centered
pair space are bounded away from zero. The comparison uses the actual row of column
counts, not the limit of its weights. For an error bound to the limiting mixture one
must also control how fast those weights converge. The discrepancy is CDF distance,
not total variation between a discrete law and a continuous law.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, Theorem 5.1, displayed CDF comparison](https://arxiv.org/abs/2109.15261v3).

The covariance-matched variant follows from the convex-set normal approximation for
the normalized vector: its ball events give the squared-norm CDF. Uniformly positive
component weights bound the norm of the whitening operator. -/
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

This formulation applies the triangular-array CLT to the centered vectors under
independent block permutations and then maps their Euclidean norms. -/
theorem_wanted block_limit_lindeberg (N : ℕ) (hN : 4 ≤ N) (B : ℕ → Blocks N)
    (hT : Tendsto (fun p => (B p).total) atTop atTop)
    (hB : Tendsto (fun p => (B p).size) atTop atTop) (a b : ℝ≥0)
    (ha : Tendsto (fun p => vertexWeight N (blockCovariance (B p))) atTop (𝓝 (a : ℝ)))
    (hb : Tendsto (fun p => interactionWeight (blockCovariance (B p))) atTop (𝓝 (b : ℝ)))
    (hL : ∀ ε > 0, Tendsto (fun p => blockLindeberg (B p) ε) atTop (𝓝 0)) :
    WeakLimit (fun p => blockLaw (B p)) (chiSquareMixture N a b)

end WantedExt.Biology.HammingExchangeability
