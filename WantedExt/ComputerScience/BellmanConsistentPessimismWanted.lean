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

/-- **Bellman-consistent pessimism for offline policy selection.** Let $M$ be a stochastic Markov
decision process with finite state set $S$, finite action set $A$, transition probabilities $P(s'
\mid s, a)$ and rewards $R(s, a) \in [0, R_{\max}]$, let $0 \le \gamma < 1$, let $s_0 \in S$ and let
$V_{\max} = R_{\max} / (1 - \gamma)$. Let $\Pi$ be a finite nonempty set of stochastic policies and
$F$ a finite nonempty set of functions $S \times A \to [0, V_{\max}]$; for a function $f$ on $S
\times A$ write $f(s, \pi) = \sum_a \pi(a \mid s) f(s, a)$. Let $n \ge 1$, let $\mu$ be a
probability distribution on $S \times A$, and let $D = ((s_i, a_i), s'_i)_{i < n}$ have positive
probability under the law $\nu$ that draws the pairs $(s_i, a_i)$ independently from $\mu$ and each
$s'_i$ from $P(\cdot \mid s_i, a_i)$. Let $D'$ be the dataset of the tuples $(s_i, a_i, R(s_i, a_i),
s'_i)$, and on it let $\mathcal L(f', f, \pi) = \frac1n \sum_i (f'(s_i, a_i) - R(s_i, a_i) - \gamma
f(s'_i, \pi))^2$, $\mathcal E(f, \pi) = \mathcal L(f, f, \pi) - \min_{f' \in F} \mathcal L(f', f,
\pi)$ and, for $\varepsilon > 0$, $F_{\pi, \varepsilon} = \{f \in F : \mathcal E(f, \pi) \le
\varepsilon\}$, the version space of $\pi$.

If every version space $F_{\pi, \varepsilon}$ with $\pi \in \Pi$ is nonempty, then: for every $\pi
\in \Pi$ and $f \in F$ the minimum of $\mathcal L(\cdot, f, \pi)$ over $F$ is attained at some $g
\in F$, and $\mathcal E(f, \pi) = \mathcal L(f, f, \pi) - \mathcal L(g, f, \pi)$; for every $\pi \in
\Pi$ there are $f_{\pi, \min}, f_{\pi, \max} \in F_{\pi, \varepsilon}$ minimizing and maximizing $f
\mapsto f(s_0, \pi)$ over $F_{\pi, \varepsilon}$, with difference $\Delta f_\pi = f_{\pi, \max} -
f_{\pi, \min}$; and some $\hat\pi \in \Pi$ maximizes $f_{\pi, \min}(s_0, \pi)$ over $\pi \in \Pi$.
Ties may be broken arbitrarily. No statistical error or regret guarantee is asserted.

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
