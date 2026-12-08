/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.MDP.StochasticPolicy
public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess

@[expose] public section

open Convexity

namespace Cslib.Algorithms.Lean.MarkovDecision

/-- **Discounted state-action density ratio.** For finite nonempty state and action spaces, let
`d p = occupancy M γ hM hγ0 hγ1 (fun s a => πe.prob s a) ⟨πe.prob_nonneg, πe.sum_prob⟩ μ.weights p`
be the evaluation policy's normalized discounted occupancy from `μ`, and let
`b (s, a) = ν.weights s * πb.prob s a` be the data distribution over state-action pairs, with
arbitrary state distribution `ν`; it need not be the behavior policy's occupancy. The ratio is
`w p = d p / b p`, where Lean's convention `x / 0 = 0` gives the page's zero extension at pairs
with `b p = 0`; values at zero-mass pairs do not affect expectations under `b`. Coverage
`d p ≤ Cw * b p` is assumed explicitly by users of the ratio (see
`discountedStateActionDensityRatio_return`): a bound on the zero-extended ratio alone does not
imply it. `M.reward` is the conditional mean reward.

Source: M. Uehara, J. Huang and N. Jiang, *Minimax Weight and Q-Function Learning for
Off-Policy Evaluation*, ICML 2020, PMLR 119:9659–9668, arXiv:1910.12809v4,
§§2–4, equations (1)–(4) and Assumptions 1–2 (finite spaces with counting measure). -/
public noncomputable def discountedStateActionDensityRatio {S A : Type*}
    [Fintype S] [Nonempty S] [DecidableEq S] [Fintype A] [Nonempty A]
    (M : MDP S A ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (πe πb : Simplex.StochasticPolicy S A) (μ ν : StdSimplex ℝ S) :
    S × A → ℝ :=
  fun p =>
    occupancy M γ hM hγ0 hγ1 (fun s a => πe.prob s a)
      ⟨πe.prob_nonneg, πe.sum_prob⟩ μ.weights p /
      (ν.weights p.1 * πb.prob p.1 p.2)

/-- **Return identity for the discounted state-action density ratio.** Under the coverage
condition `d p ≤ Cw * b p` for every pair `p`, with `d` the target policy's normalized
discounted occupancy and `b (s, a) = ν.weights s * πb.prob s a` the data distribution, the
target policy's normalized return `(1 - γ) * ∑ s, μ.weights s * V^{πe} s` equals the
data-weighted expectation `∑ p, b p * w p * M.reward p.1 p.2`, where `w` is
`discountedStateActionDensityRatio`. `M.reward` is the conditional mean reward. Finite nonempty
`S` and `A` instantiate the source's finite `𝒳` with counting measure.

Source: M. Uehara, J. Huang and N. Jiang, *Minimax Weight and Q-Function Learning for
Off-Policy Evaluation*, ICML 2020, PMLR 119:9659–9668, arXiv:1910.12809v4,
§§2–4, in particular the identity `R_{πe} = R_w[w_{πe/πb}]` and Assumptions 1–2. -/
public theorem_wanted discountedStateActionDensityRatio_return {S A : Type*}
    [Fintype S] [Nonempty S] [DecidableEq S] [Fintype A] [Nonempty A]
    (M : MDP S A ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (πe πb : Simplex.StochasticPolicy S A) (μ ν : StdSimplex ℝ S) (Cw : ℝ)
    (hcov : ∀ p : S × A,
      occupancy M γ hM hγ0 hγ1 (fun s a => πe.prob s a)
        ⟨πe.prob_nonneg, πe.sum_prob⟩ μ.weights p ≤
        Cw * (ν.weights p.1 * πb.prob p.1 p.2)) :
    ∑ p : S × A, (ν.weights p.1 * πb.prob p.1 p.2) *
      discountedStateActionDensityRatio M γ hM hγ0 hγ1 πe πb μ ν p *
      M.reward p.1 p.2 =
      (1 - γ) * ∑ s, μ.weights s * Simplex.stochValue M γ hM hγ0 hγ1 πe s

end Cslib.Algorithms.Lean.MarkovDecision

end
