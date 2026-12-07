/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.SFSCovariance
public import MathlibExt.Probability.Statistics.CovarianceMatrix
public import Mathlib.Analysis.SpecificLimits.Basic

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Topology

namespace WantedExt.Economics.PortfolioDiversification

open MathlibExt.Probability.Finance.PortfolioVariance (covMatrix)

/-- For square-integrable real returns on a probability space and arbitrary real weights,
portfolio variance is the double sum of weighted covariances and the covariance-matrix
quadratic form `wᵀ Σ w`. For a sequence of pairwise uncorrelated returns with variances
bounded by a common `σ²`, the equal-weight portfolio of its first `n ≥ 1` returns has variance
`(∑ i < n, Var(R i)) / n² ≤ σ²/n`, and these portfolio variances tend to zero.

Indices start at zero. The `n = 0` term of the variance sequence is the empty sum, hence zero;
it does not affect the limit. Weights may be signed and need not sum to one. Uncorrelatedness
means zero covariance between distinct indices; individual variances need not be equal.
The weighted expansion uses
`MathlibExt.Biology.PopulationGenetics.Coalescent.SFSCovariance.variance_sum_eq_sum_covariance`.

Source: S. R. Das, *Portfolio Optimization*, in *Data Science: Theories, Models, Algorithms,
and Analytics*, § "Diversification of a portfolio",
<http://srdas.github.io/MLBook2/31_PortfolioOptimization.html>.
The source gives the diversification formula; the uniform bound and sequence limit are
its consequences for uncorrelated returns. -/
public theorem_wanted portfolioVarianceAndDiversification {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (∀ (n : ℕ) (R : Fin n → Ω → ℝ) (hR : ∀ i, MemLp (R i) 2 μ) (w : Fin n → ℝ),
      Var[fun ω => ∑ i, w i * R i ω; μ] = ∑ i, ∑ j, w i * w j * cov[R i, R j; μ] ∧
        Var[fun ω => ∑ i, w i * R i ω; μ] = w ⬝ᵥ (covMatrix μ R *ᵥ w)) ∧
    (∀ (R : ℕ → Ω → ℝ) (σ : ℝ) (hR : ∀ i, MemLp (R i) 2 μ)
      (huncorr : ∀ i j, i ≠ j → cov[R i, R j; μ] = 0) (hσ : ∀ i, Var[R i; μ] ≤ σ ^ 2),
      let V : ℕ → ℝ := fun n => Var[fun ω => ∑ i ∈ range n, (1 / (n : ℝ)) * R i ω; μ]
      (∀ (n : ℕ) (hn : 0 < n),
        V n = (∑ i ∈ range n, Var[R i; μ]) / (n : ℝ) ^ 2 ∧ V n ≤ σ ^ 2 / (n : ℝ)) ∧
        Tendsto V atTop (𝓝 0))

end WantedExt.Economics.PortfolioDiversification
