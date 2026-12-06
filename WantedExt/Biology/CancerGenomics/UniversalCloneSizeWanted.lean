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
* `tendsto_rpow_mul_limitMass` (Corollary 3): `k^{γ + 1} · limitMass β δ k → Γ(1 + γ) / λ^γ`
  as `k → ∞`, where `limitMass β δ k` is the large-time limit of `(a_t / n_t) P(Y_t = k)`
  (`tendsto_clonePmf`).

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

/-- **Three regimes of the clone size mean and variance.** Let `n` be a general growth function
with growth exponent `δ = lim_{t → ∞} log n_t / t`, let the death rate satisfy `0 ≤ β < 1`, and
write `λ = 1 - β`, `m_t = E[Y_t] = ∑_k k P(Y_t = k)` and `v_t = ∑_k k² P(Y_t = k) - m_t²` for the
mean and variance of the clone size law `P(Y_t = k) = clonePmf n β t k`. Call `f`
subexponential when `log f(t) / t → 0` as `t → ∞`. Then, as `t → ∞`:

* if `λ < δ`, `m_t → δ / (δ - λ)`;
* if `δ = λ`, `m_t ∼ s₁(t)` for a subexponential `s₁` with `s₁(t) → ∞`;
* if `δ < λ`, `m_t ∼ e^{(λ - δ) t} s₂(t)` for a subexponential `s₂`;
* if `2 λ < δ`, `v_t → (δ / λ) (2 / (δ - 2 λ) - (2 - λ) / (δ - λ)) - (δ / (δ - λ))²`;
* if `δ = 2 λ`, `v_t ∼ s₃(t)` for a subexponential `s₃` with `s₃(t) → ∞`;
* if `δ < 2 λ`, `v_t ∼ e^{(2 λ - δ) t} s₄(t)` for a subexponential `s₄`.

Source: M. D. Nicholson, T. Antal, Bull. Math. Biol. 78 (2016) 2243–2276, arXiv:1604.04936v2,
Theorem 2 and Definition 1. -/
public theorem_wanted cloneMoments_regimes {n : ℝ → ℝ} {β δ : ℝ} (hn : IsGrowthFunction n)
    (hδ : Tendsto (fun t => log (n t) / t) atTop (𝓝 δ)) (hβ0 : 0 ≤ β) (hβ : β < 1) :
    (1 - β < δ → Tendsto (fun t => ∑' k : ℕ, (k : ℝ) * clonePmf n β t k) atTop
        (𝓝 (δ / (δ - (1 - β))))) ∧
      (δ = 1 - β → ∃ s₁ : ℝ → ℝ, Tendsto (fun t => log (s₁ t) / t) atTop (𝓝 0) ∧
        Tendsto s₁ atTop atTop ∧
        (fun t => ∑' k : ℕ, (k : ℝ) * clonePmf n β t k) ~[atTop] s₁) ∧
      (δ < 1 - β → ∃ s₂ : ℝ → ℝ, Tendsto (fun t => log (s₂ t) / t) atTop (𝓝 0) ∧
        (fun t => ∑' k : ℕ, (k : ℝ) * clonePmf n β t k) ~[atTop]
          fun t => exp ((1 - β - δ) * t) * s₂ t) ∧
      (2 * (1 - β) < δ → Tendsto (fun t => ∑' k : ℕ, (k : ℝ) ^ 2 * clonePmf n β t k -
          (∑' k : ℕ, (k : ℝ) * clonePmf n β t k) ^ 2) atTop
        (𝓝 (δ / (1 - β) * (2 / (δ - 2 * (1 - β)) - (2 - (1 - β)) / (δ - (1 - β))) -
          (δ / (δ - (1 - β))) ^ 2))) ∧
      (δ = 2 * (1 - β) → ∃ s₃ : ℝ → ℝ, Tendsto (fun t => log (s₃ t) / t) atTop (𝓝 0) ∧
        Tendsto s₃ atTop atTop ∧
        (fun t => ∑' k : ℕ, (k : ℝ) ^ 2 * clonePmf n β t k -
          (∑' k : ℕ, (k : ℝ) * clonePmf n β t k) ^ 2) ~[atTop] s₃) ∧
      (δ < 2 * (1 - β) → ∃ s₄ : ℝ → ℝ, Tendsto (fun t => log (s₄ t) / t) atTop (𝓝 0) ∧
        (fun t => ∑' k : ℕ, (k : ℝ) ^ 2 * clonePmf n β t k -
          (∑' k : ℕ, (k : ℝ) * clonePmf n β t k) ^ 2) ~[atTop]
          fun t => exp ((2 * (1 - β) - δ) * t) * s₄ t)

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

/-- **Power-law tail of the limiting clone size law.** For death rate `0 ≤ β < 1` and growth
exponent `δ ≥ 0`, with `γ = δ / (1 - β)`, the large-time limit
`limitMass β δ k = lim_{t → ∞} (a_t / n_t) P(Y_t = k)` (`tendsto_clonePmf`) satisfies
`k^{γ + 1} · limitMass β δ k → Γ(1 + γ) / (1 - β)^γ` as `k → ∞`.

Source: M. D. Nicholson, T. Antal, Bull. Math. Biol. 78 (2016) 2243–2276, arXiv:1604.04936v2,
Corollary 3. -/
public theorem_wanted tendsto_rpow_mul_limitMass {β δ : ℝ} (hδ : 0 ≤ δ) (hβ0 : 0 ≤ β)
    (hβ : β < 1) :
    Tendsto (fun k : ℕ => (k : ℝ) ^ (δ / (1 - β) + 1) * limitMass β δ k) atTop
      (𝓝 (Gamma (1 + δ / (1 - β)) / (1 - β) ^ (δ / (1 - β))))

end WantedExt.Biology.CancerGenomics.UniversalCloneSizeWanted
