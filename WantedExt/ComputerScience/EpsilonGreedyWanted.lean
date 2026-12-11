/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.MDP.IncreasinglyGreedy

@[expose] public section

set_option autoImplicit false

open Finset

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

/-- **Epsilon-greedy policies with non-increasing epsilon are increasingly greedy.**
Let `M` be a Markov decision process with finite nonempty state and action sets and
nonnegative transition probabilities summing to one over successor states. Let
`Q : ℕ → S × A → ℝ` be Q-functions and `ε : ℕ → ℝ` be a non-increasing sequence in `[0, 1]`.
For each `k` and state `y`, choose an action `g k y` maximizing `Q k (y, ·)`, with ties
resolved arbitrarily, and let the stochastic policy `π k` satisfy
`(π k).prob y b = (1 - ε k) * (if b = g k y then 1 else 0) + ε k / Fintype.card A`.
Then `π` is increasingly greedy with respect to `Q`: for every `k`,
`stateActionKernel M (π k) *ᵥ Q (k + 1) ≤ stateActionKernel M (π (k + 1)) *ᵥ Q (k + 1)`.

Source: R. Munos, T. Stepleton, A. Harutyunyan and M. G. Bellemare,
*Safe and Efficient Off-Policy Reinforcement Learning*, Advances in Neural Information
Processing Systems 29 (NIPS 2016), Appendix B, Lemma 2 and its proof,
[arXiv:1606.02647v2](https://arxiv.org/abs/1606.02647v2). -/
theorem_wanted isIncreasinglyGreedy_of_epsilonGreedy
    {S A : Type*} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A] [DecidableEq A]
    (M : MDP S A ℝ)
    (hP_nonneg : ∀ x a y, 0 ≤ M.prob x a y)
    (hP_sum : ∀ x a, ∑ y, M.prob x a y = 1)
    (Q : ℕ → S × A → ℝ) (ε : ℕ → ℝ)
    (hε_nonneg : ∀ k, 0 ≤ ε k)
    (hε_le_one : ∀ k, ε k ≤ 1)
    (hε_mono : ∀ k, ε (k + 1) ≤ ε k)
    (g : ℕ → S → A)
    (hg : ∀ k y b, Q k (y, b) ≤ Q k (y, g k y))
    (π : ℕ → StochasticPolicy S A)
    (hπ : ∀ k y b, (π k).prob y b =
      (1 - ε k) * (if b = g k y then 1 else 0) + ε k / (Fintype.card A : ℝ)) :
    IsIncreasinglyGreedy M π Q

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
