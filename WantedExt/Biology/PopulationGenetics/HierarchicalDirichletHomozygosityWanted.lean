/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.HierarchicalDirichletHomozygosity
public import MathlibExt.Probability.HierarchicalDirichletProcess
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Central limit theorem for the homozygosity of the hierarchical Dirichlet process

Let `Z = (Z₀, Z₁, …)` be the weights of one group of the hierarchical Dirichlet process with level
one concentration `α > 0` and level two concentration `β > 0`
(`ProbabilityTheory.hdpWeightMeasure`): `V` has the GEM(α) law, and given `V` the proportions
`W_n` are independent with `W_n ∼ Beta(β V_n, β (1 - ∑_{k ≤ n} V_k))`, and
`Z_n = W_n ∏_{k<n} (1 - W_k)`. For `m ≥ 2`, its `m`-th order homozygosity is
`H_m(α, β) = ∑ₙ Z_n ^ m` (`homozygosity m Z`).

Feng and Paguyo (2025, Theorem 1.1) show that, as `α → ∞` and `β → ∞` with `α / β → c ∈ (0, ∞)`,
`√β (H_m(α, β) - f(β; m, α / β)) / f(β; m, c)` converges in distribution to a centred normal law
with variance `σ_c²`, where `f(β; m, r) = β ^ (1 - m) ∑_{j=1}^m [m j] Γ(j) r ^ (1 - j)`
(`hdpHomozygosityScale`), `[m j]` are the unsigned Stirling numbers of the first kind, and `σ_c²`
is `hdpHomozygosityVariance m c`. The limit along `α, β → ∞` with `α / β → c` is written along
every sequence of parameters with those limits.

## References

* S. Feng, J. E. Paguyo, *Central limit theorems associated with the hierarchical Dirichlet
  process*, Stochastic Process. Appl. 190 (2025), 104767, Theorem 1.1, numbered as in
  arXiv:2404.16034v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open Domains.Biology.PopulationGenetics.HierarchicalDirichletHomozygosity

namespace WantedExt.Biology.PopulationGenetics.HierarchicalDirichletHomozygosityWanted

/-- **Central limit theorem for the homozygosity of the hierarchical Dirichlet process**
(Feng–Paguyo 2025, Theorem 1.1). Let `m ≥ 2` and `c > 0`, and let `α_k, β_k` be positive reals with
`α_k → ∞`, `β_k → ∞` and `α_k / β_k → c` as `k → ∞`. Let `Z` have the law
`hdpWeightMeasure α_k _ β_k` of the weights of one group of the hierarchical Dirichlet process with
level one concentration `α_k` and level two concentration `β_k` (`V` has the GEM(`α_k`) law, given
`V` the proportions `W_n` are independent with `W_n ∼ Beta(β_k V_n, β_k (1 - ∑_{j ≤ n} V_j))`, and
`Z_n = W_n ∏_{j<n} (1 - W_j)`), and let `H_m(α_k, β_k) = ∑ₙ Z_n ^ m` (`homozygosity m Z`). Then
`√β_k (H_m(α_k, β_k) - f(β_k; m, α_k / β_k)) / f(β_k; m, c)` converges in distribution to the
centred normal law with variance `σ_c²`, where
`f(β; m, r) = β ^ (1 - m) ∑_{j=1}^m [m j] Γ(j) r ^ (1 - j)` (`hdpHomozygosityScale m β r`), `[m j]`
is the unsigned Stirling number of the first kind and `σ_c²` is `hdpHomozygosityVariance m c`
(the law is `gaussianReal 0 σ_c².toNNReal`, which would read a negative `σ_c²` as `0`). -/
theorem_wanted tendstoInDistribution_hdpHomozygosity {m : ℕ} (hm : 2 ≤ m) {c : ℝ} (hc : 0 < c)
    {α β : ℕ → ℝ} (hα : ∀ k, 0 < α k) (hβ : ∀ k, 0 < β k)
    (hα_top : Tendsto α atTop atTop) (hβ_top : Tendsto β atTop atTop)
    (hαβ : Tendsto (fun k ↦ α k / β k) atTop (𝓝 c)) :
    TendstoInDistribution
      (fun k (z : ℕ → ℝ) ↦ √(β k) *
        (homozygosity m z - hdpHomozygosityScale m (β k) (α k / β k)) /
          hdpHomozygosityScale m (β k) c)
      atTop id (fun k ↦ hdpWeightMeasure (α k) (hα k) (β k))
      (gaussianReal 0 (hdpHomozygosityVariance m c).toNNReal)

end WantedExt.Biology.PopulationGenetics.HierarchicalDirichletHomozygosityWanted
