/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.UniversalCloneSize
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Domains.Biology.CancerGenomics.UniversalCloneSizeTendstoRpowMulLimitMass
public import Domains.Biology.CancerGenomics.UniversalCloneSizeCloneMomentsRegimes

/-!
# Large-time moments, limit law and tail of the clone size under general growth

Statements about the clone size `Y_t` of
`Domains.Biology.CancerGenomics.UniversalCloneSize`: a wild-type population with general growth
function `n` (`IsGrowthFunction`) and growth exponent `δ = lim_{t → ∞} log n_t / t` seeds
mutant clones, each a birth–death process with birth rate `1` and death rate `0 ≤ β < 1`, so the
mutant fitness is `λ = 1 - β` and `γ = δ / λ`. The law of `Y_t` is `clonePmf n β t`.

* `cloneMoments_regimes` (Theorem 2): the mean `E[Y_t]` tends to `δ / (δ - λ)` when `λ < δ`,
  grows like a subexponential function tending to infinity when `δ = λ`, and like
  `e^{(λ - δ) t}` times a subexponential function when `δ < λ`; the variance has the same three
  regimes around `δ = 2 λ`, with limit
  `(δ / λ) (2 / (δ - 2 λ) - (2 - λ) / (δ - λ)) - (δ / (δ - λ))²` when `2 λ < δ`. A function `f`
  is subexponential when `log f(t) / t → 0` (Definition 1).
* `tendsto_clonePmf_hypergeometric` (Corollary 1): for `δ > 0`,
  `P(Y_t = 0) → 1 - λ ₂F₁(1, γ; 1 + γ; β)` and, for `k ≥ 1`,
  `P(Y_t = k) → δ Γ(k) / (γ + 1)_k · ₂F₁(k, γ; 1 + γ + k; β)`.

`tendsto_rpow_mul_limitMass` is proved in
`Domains.Biology.CancerGenomics.UniversalCloneSizeTendstoRpowMulLimitMass`.

## References

* M. D. Nicholson, T. Antal, *Universal asymptotic clone size distribution for general population
  growth*, Bull. Math. Biol. 78 (2016) 2243–2276, <https://doi.org/10.1007/s11538-016-0221-x>;
  numbering from arXiv:1604.04936v2: Definition 1, Theorem 2, Corollaries 1 and 3, and
  Appendix D.
-/

@[expose] public section

open Real Filter Topology Asymptotics
open Domains.Biology.CancerGenomics.UniversalCloneSize

namespace WantedExt.Biology.CancerGenomics.UniversalCloneSizeWanted

/-- **Hypergeometric limit law for exponential-type growth.** Let `n` be a general growth
function with growth exponent `δ = lim_{t → ∞} log n_t / t > 0`, let the death rate satisfy
`0 ≤ β < 1`, and write `γ = δ / (1 - β)`. Then, as `t → ∞`,
`P(Y_t = 0) → 1 - (1 - β) ₂F₁(1, γ; 1 + γ; β)` and, for every `k ≥ 1`,
`P(Y_t = k) → δ Γ(k) / (γ + 1)_k · ₂F₁(k, γ; 1 + γ + k; β)`, where `(x)_k` is the rising
factorial and `P(Y_t = k) = clonePmf n β t k`.

Source: M. D. Nicholson, T. Antal, Bull. Math. Biol. 78 (2016) 2243–2276, arXiv:1604.04936v2,
Corollary 1. -/
public theorem_wanted tendsto_clonePmf_hypergeometric {n : ℝ → ℝ} {β δ : ℝ}
    (hn : IsGrowthFunction n) (hδ : Tendsto (fun t => log (n t) / t) atTop (𝓝 δ))
    (hδ0 : 0 < δ) (hβ0 : 0 ≤ β) (hβ : β < 1) :
    Tendsto (fun t => clonePmf n β t 0) atTop
        (𝓝 (1 - (1 - β) * ordinaryHypergeometric (1 : ℝ) (δ / (1 - β)) (1 + δ / (1 - β)) β)) ∧
      ∀ k : ℕ, 1 ≤ k → Tendsto (fun t => clonePmf n β t k) atTop
        (𝓝 (δ * Gamma k / (ascPochhammer ℝ k).eval (δ / (1 - β) + 1) *
          ordinaryHypergeometric (k : ℝ) (δ / (1 - β)) (1 + δ / (1 - β) + k) β))

end WantedExt.Biology.CancerGenomics.UniversalCloneSizeWanted
