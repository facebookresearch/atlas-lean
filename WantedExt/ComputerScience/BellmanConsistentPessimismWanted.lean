/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.MDP.BellmanConsistentDistributionShift
public import CSLibExt.Algorithms.Lean.MDP.BellmanConsistentPessimism
public import Mathlib.Data.Finset.Max

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

/-- **Bellman-consistent pessimism for offline policy selection.** In a finite stochastic MDP
with rewards in `[0, Rmax]`, discount `0 ≤ γ < 1`, deterministic initial state `s₀`, and finite
nonempty policy and value classes, each value function is bounded by `Vmax = Rmax / (1 - γ)`.
The law `ν` of the indexed data is the product of the transition masses under `μ` and `M.prob`;
`D` is a realization of that law. Each entry `((s, a), s')` represents `(s, a, M.reward s a, s')`,
so repeated observations retain their multiplicity, and `D'` is the dataset of these tuples, on
which the existing `BellmanConsistentPessimism.loss`, `BellmanConsistentPessimism.bellmanError`
and `BellmanConsistentPessimism.versionSpace` are evaluated.

For `ε > 0`, suppose every candidate policy's version space is nonempty. All regression minima
are attained, and there exist initial-state minimizing and maximizing functions in each version
space, their pointwise difference, and a policy maximizing the minimizing initial-state value.
The extrema and the policy may break ties arbitrarily. No minimum over an empty version space
is assigned a value. Here `f(s, π)` is the existing `π.expect f s`, and the policy return `J(π)`
is the existing `stochValue M γ hM hγ0 hγ1 π s₀`. The selection criterion uses only the initial
state among Bellman-consistent functions. No statistical error or regret guarantee is asserted.

Source: T. Xie, C.-A. Cheng, N. Jiang, P. Mineiro and A. Agarwal, *Bellman-consistent Pessimism
for Offline Reinforcement Learning*, Advances in Neural Information Processing Systems 34
(NeurIPS 2021), pp. 6683–6694, https://arxiv.org/abs/2106.06926v6, §2–§3, Eqs. (3.1)–(3.2)
and the definitions of the initial-state extrema and their difference. -/
theorem_wanted exists_bellmanConsistentPessimism {S A : Type*} [Fintype S] [Fintype A]
    (M : MDP S A ℝ) (hM : M.Stochastic) (γ Rmax Vmax : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hR : ∀ s a, M.reward s a ∈ Set.Icc 0 Rmax) (hVmax : Vmax = Rmax / (1 - γ)) (s₀ : S)
    (policies : Finset (StochasticPolicy S A)) (hPolicies : policies.Nonempty)
    (F : Finset (S × A → ℝ))
    (hF : F.Nonempty) (hFbound : ∀ f ∈ F, ∀ p, f p ∈ Set.Icc 0 Vmax)
    (n : ℕ) (hn : 1 ≤ n) (μ : PMF (S × A)) (ν : PMF (Fin n → (S × A) × S))
    (hν : ∀ D, ν D = ∏ i, μ (D i).1 * ENNReal.ofReal
      (M.prob (D i).1.1 (D i).1.2 (D i).2))
    (D : Fin n → (S × A) × S) (hD : D ∈ ν.support)
    (D' : Fin n → S × A × ℝ × S)
    (hD' : ∀ i, D' i = ((D i).1.1, (D i).1.2, M.reward (D i).1.1 (D i).1.2, (D i).2))
    (ε : ℝ) (hε : 0 < ε)
    (hVersion : ∀ π ∈ policies, (BellmanConsistentPessimism.versionSpace γ D' F hF ε π).Nonempty) :
    ∃ (πhat : {π // π ∈ policies})
      (fmin fmax Δf : {π // π ∈ policies} → S × A → ℝ),
      (∀ (π : {π // π ∈ policies}) (f : S × A → ℝ), f ∈ F →
        ∃ g ∈ F,
          (∀ g' ∈ F, BellmanConsistentPessimism.loss γ D' g f π.val ≤
            BellmanConsistentPessimism.loss γ D' g' f π.val) ∧
          BellmanConsistentPessimism.bellmanError γ D' F hF f π.val =
            BellmanConsistentPessimism.loss γ D' f f π.val -
              BellmanConsistentPessimism.loss γ D' g f π.val) ∧
      (∀ π : {π // π ∈ policies},
        fmin π ∈ BellmanConsistentPessimism.versionSpace γ D' F hF ε π.val ∧
        (∀ f ∈ BellmanConsistentPessimism.versionSpace γ D' F hF ε π.val,
          π.val.expect (fmin π) s₀ ≤ π.val.expect f s₀) ∧
        fmax π ∈ BellmanConsistentPessimism.versionSpace γ D' F hF ε π.val ∧
        (∀ f ∈ BellmanConsistentPessimism.versionSpace γ D' F hF ε π.val,
          π.val.expect f s₀ ≤ π.val.expect (fmax π) s₀) ∧
        (∀ p, Δf π p = fmax π p - fmin π p)) ∧
      (∀ π : {π // π ∈ policies},
        π.val.expect (fmin π) s₀ ≤ πhat.val.expect (fmin πhat) s₀)

end Cslib.Algorithms.Lean.MarkovDecision.Simplex

end
