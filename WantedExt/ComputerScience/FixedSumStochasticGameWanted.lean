/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.MDP.FixedSumStochasticGame

/-! # Fixed-sum stochastic games: wanted specification -/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.FixedSumStochasticGame

universe u

/-- The defining data and return semantics of a finite fixed-sum stochastic game. -/
structure Specification {S A B : Type u} [Fintype S] [Fintype A] [Fintype B]
    [Nonempty S] [Nonempty A] [Nonempty B] [DecidableEq S]
    (G : FixedSumStochasticGame S A B) : Prop where
  stage_payoffs : ∀ (s : S) (σ : ∀ p, stageActions A B p),
    (G.stageGame s).payoff false σ = G.reward s (σ false, σ true) ∧
      (G.stageGame s).payoff true σ = G.adversaryReward s (σ false, σ true)
  fixed_sum : ∀ s, ∃ c : ℝ, ∀ ab,
    G.reward s ab + G.adversaryReward s ab = c
  payoff_bounds : ∀ s ab,
    G.reward s ab ∈ Set.Icc 0 G.rmax ∧ G.adversaryReward s ab ∈ Set.Icc 0 G.rmax
  transition_nonnegative : ∀ s ab t, 0 ≤ G.prob s ab t
  transition_sum : ∀ s ab, ∑ t, G.prob s ab t = 1
  history_zero : History S A B 0 = S
  history_step : ∀ t : ℕ,
    History S A B (t + 1) = (History S A B t × (((A × B) × (ℝ × ℝ)) × S))
  policies : ∀ X : Type u, Policy S A B X = ((t : ℕ) → History S A B t → PMF X)
  average_return : ∀ (s : S) (π : Policy S A B A) (ρ : Policy S A B B) (T : ℕ+),
    G.averageValue s π ρ T =
      (∑ t ∈ Finset.range T,
        HistoryPolicy.expectedReward G.toMDP G.stochastic (G.jointPolicy π ρ) s t) / (T : ℕ)
  guaranteed_return : ∀ (s : S) (π : Policy S A B A) (T : ℕ+),
    ∃ ρ : Policy S A B B, G.guaranteedValue s π T = G.averageValue s π ρ T ∧
      ∀ ρ' : Policy S A B B, G.averageValue s π ρ T ≤ G.averageValue s π ρ' T
  long_run_return : ∀ (s : S) (π : Policy S A B A),
    G.longRunValue s π = Filter.liminf (fun T : ℕ+ => G.guaranteedValue s π T) Filter.atTop
  policy_value : ∀ π : Policy S A B A,
    ∃ s : S, G.value π = G.longRunValue s π ∧
      ∀ s' : S, G.longRunValue s π ≤ G.longRunValue s' π
  mixing_policies : ∀ (ε : ℝ), 0 < ε → ∀ (T : ℕ+) (π : Policy S A B A),
    π ∈ G.mixingPolicies ε T ↔
      ∀ (s : S) (ρ : Policy S A B B) (t : ℕ+), T ≤ t →
        G.value π - ε < G.averageValue s π ρ t
  mixing_time : ∀ (ε : ℝ) (hε : 0 < ε) (π : Policy S A B A),
    IsLeast {T : ℕ+ | π ∈ G.mixingPolicies ε T} (G.returnMixingTime hε π)
  restricted_optimum : ∀ (ε : ℝ), 0 < ε → ∀ (T : ℕ+) (s : S),
    G.optValue ε T s = ⨆ π : G.mixingPolicies ε T, G.guaranteedValue s π T
  mdp_specialization : ∀ uB : Unique B, letI := uB;
    ∀ (s : S) (π : Policy S A B A) (T : ℕ+),
      (∀ ρ : Policy S A B B, G.averageValue s π ρ T = G.guaranteedValue s π T) ∧
        G.guaranteedValue s π T =
          (∑ t ∈ Finset.range T,
            HistoryPolicy.expectedReward G.agentMDP G.agentMDP_stochastic (G.mdpPolicy π) s t) /
              (T : ℕ)

/-- **Fixed-sum stochastic game and its values.** At each state a strategic-form stage game
pays the agent and adversary with a constant sum, with both payoffs in `[0, R_max]`, and the
joint action selects a nonnegative transition row summing to one. Histories record states,
joint actions and both rewards; either player's policy assigns an action distribution to
each history. The finite-horizon return is the expected undiscounted average agent reward.
Its guaranteed value is a minimum over adversary policies, its long-run value is the lower
limit of those guarantees, and the policy value is their minimum over start states.
For `ε > 0`, mixing membership requires every adversary and every start state to give a return
strictly greater than the policy value minus `ε` at all horizons from `T` onward; the return
mixing time is the least such positive horizon. The restricted optimum is the supremum of
guaranteed finite-horizon returns from the specified start state. With one adversary action,
these returns are those of the induced MDP.

The finite nonempty types represent the source's state and action sets. Taking `B = A` gives
its common action set; allowing distinct action types also includes the MDP case. The reused
trajectory law draws the players' actions independently conditional on history, the standard
behavioral-policy convention. The source leaves the start state of `Opt` unspecified; it is
an explicit argument here. The reused real supremum is zero for an empty mixing-policy set;
no maximizing policy is asserted.

Source: R. I. Brafman and M. Tennenholtz, "R-max – A General Polynomial Time Algorithm for
Near-Optimal Reinforcement Learning", Journal of Machine Learning Research 3 (2002), 213–231,
Definition 1 (Section 2.1, p. 216), histories, policies and values (p. 217), and adversarial
ε-return mixing time and restricted optimal return (Section 2.2, pp. 217–218),
https://www.jmlr.org/papers/volume3/brafman02a/brafman02a.pdf. -/
theorem_wanted fixedSumStochasticGame_spec {S A B : Type u}
    [Fintype S] [Fintype A] [Fintype B] [Nonempty S] [Nonempty A] [Nonempty B]
    [DecidableEq S] (G : FixedSumStochasticGame S A B) : Specification G

end Cslib.Algorithms.Lean.MarkovDecision.FixedSumStochasticGame
