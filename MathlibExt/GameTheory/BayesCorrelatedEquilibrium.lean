/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Bayes correlated equilibrium

Bergemann and Morris split a finite game of incomplete information into a basic game, which gives
the players' actions, their utilities on action profiles and payoff states, and a common prior on
the states, and an information structure, which gives the players' signals and their distribution
in each state. A decision rule assigns a distribution on action profiles to each signal profile and
state; it is a Bayes correlated equilibrium when it is obedient, so that no player, knowing her
signal and her recommended action, gains by switching to another action. The outcome a decision
rule induces is its distribution on action profiles in each state, with the signals averaged out.

## Main definitions

* `BasicGame`, `InformationStructure`, `DecisionRule`: the basic game, the information structure
  and the decision rules.
* `IsObedient`, `IsBayesCorrelatedEquilibrium`: obedience and Bayes correlated equilibrium.
* `DecisionRule.outcome`, `IsBayesCorrelatedEquilibriumOutcome`: the outcome induced by a decision
  rule and the outcomes induced by Bayes correlated equilibria.

## Implementation notes

The players, actions, states and signals form finite types. Distributions are real functions
with nonnegative values that sum to `1`, as in `NoRegretDynamics.IsDistribution`. Action and
signal profiles are dependent functions on the players, and the sums of the obedience condition
over the other players' actions and signals `a_{-i}` and `t_{-i}` are sums over the action and
signal profiles whose `i`-th entries are the given ones.

## References

* D. Bergemann and S. Morris, *Bayes correlated equilibrium and the comparison of information
  structures in games*, Cowles Foundation Discussion Paper No. 1909RRR, revised April 2015 (the
  version read), Section 2.1, Definitions 1 and 2, and Section 4, the outcomes (11) and (12);
  published in Theoretical Economics 11(2) (2016) 487–522.
-/

@[expose] public section

namespace MathlibExt.GameTheory.BayesCorrelatedEquilibrium

open Finset

variable {ι : Type*} {A T : ι → Type*} {Θ : Type*}

/-- **Basic game.** For a set `ι` of players, action sets `A i` and a finite set `Θ` of payoff
states, a basic game consists of a utility function `u_i : A × Θ → ℝ` for each player `i`
(`utility i`), where `A = ∏_i A i` is the set of action profiles, and a common prior `ψ` on `Θ`
(`prior`) with full support: `ψ(θ) > 0` for every state `θ` and `∑_θ ψ(θ) = 1`.

Source: introduced here, for the basic games `G = ((A_i, u_i)_{i=1}^I, ψ)` of D. Bergemann and
S. Morris, *Bayes correlated equilibrium and the comparison of information structures in games*,
Cowles Foundation Discussion Paper No. 1909RRR, revised April 2015, Section 2.1, which are stated
there for players `i = 1, …, I` with finite action sets and a finite set of states. -/
structure BasicGame (ι : Type*) (A : ι → Type*) (Θ : Type*) [Fintype Θ] where
  /-- The utility `u_i(a, θ)` of player `i` at the action profile `a` in the state `θ`. -/
  utility : ι → (∀ i, A i) → Θ → ℝ
  /-- The common prior `ψ(θ)` of the state `θ`. -/
  prior : Θ → ℝ
  /-- The prior has full support. -/
  prior_pos : ∀ θ, 0 < prior θ
  /-- The prior sums to `1`. -/
  sum_prior : ∑ θ, prior θ = 1

/-- **Information structure.** For a finite set `ι` of players, finite signal sets `T i` and a set
`Θ` of payoff states, an information structure is a signal distribution `π : Θ → Δ(T)`
(`signal`): for each state `θ`, probabilities `π(t | θ) ≥ 0` of the signal profiles
`t ∈ T = ∏_i T i` with `∑_t π(t | θ) = 1`.

Source: introduced here, for the information structures `S = ((T_i)_{i=1}^I, π)` of
D. Bergemann and S. Morris, *Bayes correlated equilibrium and the comparison of information
structures in games*, Cowles Foundation Discussion Paper No. 1909RRR, revised April 2015,
Section 2.1, which are stated there for players `i = 1, …, I` and a finite set of states. -/
structure InformationStructure (ι : Type*) (T : ι → Type*) (Θ : Type*) [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (T i)] where
  /-- The probability `π(t | θ)` of the signal profile `t` in the state `θ`. -/
  signal : Θ → (∀ i, T i) → ℝ
  /-- The signal probabilities are nonnegative. -/
  signal_nonneg : ∀ θ t, 0 ≤ signal θ t
  /-- The signal probabilities of each state sum to `1`. -/
  sum_signal : ∀ θ, ∑ t, signal θ t = 1

/-- **Decision rule.** For a finite set `ι` of players, finite action sets `A i`, signal sets
`T i` and a set `Θ` of payoff states, a decision rule is a map `σ : T × Θ → Δ(A)` (`prob`): for
each signal profile `t` and state `θ`, probabilities `σ(a | t, θ) ≥ 0` of the action profiles
`a ∈ A = ∏_i A i` with `∑_a σ(a | t, θ) = 1`.

Source: introduced here, for the decision rules of D. Bergemann and S. Morris, *Bayes correlated
equilibrium and the comparison of information structures in games*, Cowles Foundation Discussion
Paper No. 1909RRR, revised April 2015, Section 2.1, equation (1), which are stated there for a
basic game and an information structure `(G, S)` with players `i = 1, …, I` and finite sets of
actions, signals and states. -/
structure DecisionRule (ι : Type*) (A T : ι → Type*) (Θ : Type*) [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] where
  /-- The probability `σ(a | t, θ)` of the action profile `a` at the signal profile `t` in the
  state `θ`. -/
  prob : (∀ i, T i) → Θ → (∀ i, A i) → ℝ
  /-- The probabilities are nonnegative. -/
  prob_nonneg : ∀ t θ a, 0 ≤ prob t θ a
  /-- The probabilities at each signal profile and state sum to `1`. -/
  sum_prob : ∀ t θ, ∑ a, prob t θ a = 1

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [Fintype Θ]

/-- **Obedience.** For a basic game `G` with utilities `u_i` and prior `ψ` and an information
structure `S` with signal distribution `π`, a decision rule `σ` is obedient for `(G, S)` if, for
every player `i`, every signal `t_i ∈ T i` and all actions `a_i, a_i' ∈ A i`,
`∑_{a_{-i}, t_{-i}, θ} ψ(θ) π((t_i, t_{-i}) | θ) σ((a_i, a_{-i}) | (t_i, t_{-i}), θ)
  (u_i((a_i, a_{-i}), θ) - u_i((a_i', a_{-i}), θ)) ≥ 0`,
where the sum runs over the states `θ`, the signal profiles whose `i`-th signal is `t_i` and the
action profiles whose `i`-th action is `a_i`, and `(a_i', a_{-i})` is the action profile `a` with
its `i`-th action replaced by `a_i'`.

Source: D. Bergemann and S. Morris, *Bayes correlated equilibrium and the comparison of
information structures in games*, Cowles Foundation Discussion Paper No. 1909RRR, revised April
2015, Section 2.1, Definition 1 and inequality (2). -/
def IsObedient (G : BasicGame ι A Θ) (S : InformationStructure ι T Θ)
    (σ : DecisionRule ι A T Θ) : Prop :=
  ∀ i (tᵢ : T i) (aᵢ aᵢ' : A i),
    0 ≤ ∑ θ, ∑ t ∈ univ.filter (fun t : ∀ j, T j => t i = tᵢ),
      ∑ a ∈ univ.filter (fun a : ∀ j, A j => a i = aᵢ),
        G.prior θ * S.signal θ t * σ.prob t θ a *
          (G.utility i a θ - G.utility i (Function.update a i aᵢ') θ)

/-- **Bayes correlated equilibrium.** For a basic game `G` and an information structure `S`, a
decision rule `σ` is a Bayes correlated equilibrium (BCE) of `(G, S)` if it is obedient for
`(G, S)`.

Source: D. Bergemann and S. Morris, *Bayes correlated equilibrium and the comparison of
information structures in games*, Cowles Foundation Discussion Paper No. 1909RRR, revised April
2015, Section 2.1, Definition 2. -/
def IsBayesCorrelatedEquilibrium (G : BasicGame ι A Θ) (S : InformationStructure ι T Θ)
    (σ : DecisionRule ι A T Θ) : Prop :=
  IsObedient G S σ

/-- **Outcome induced by a decision rule.** For an information structure `S` with signal
distribution `π` and a decision rule `σ`, the outcome induced by `σ` is the map
`ν : Θ × A → ℝ` with `ν(a | θ) = ∑_{t ∈ T} σ(a | t, θ) π(t | θ)` for every state `θ` and action
profile `a`: the distribution on action profiles in each state, with the signals averaged out.

Source: D. Bergemann and S. Morris, *Bayes correlated equilibrium and the comparison of
information structures in games*, Cowles Foundation Discussion Paper No. 1909RRR, revised April
2015, Section 4, the outcomes (11) and equation (12). -/
def DecisionRule.outcome (S : InformationStructure ι T Θ) (σ : DecisionRule ι A T Θ) :
    Θ → (∀ i, A i) → ℝ :=
  fun θ a => ∑ t, σ.prob t θ a * S.signal θ t

/-- **Bayes correlated equilibrium outcome.** For a basic game `G` and an information structure
`S`, a map `ν : Θ × A → ℝ` is a Bayes correlated equilibrium outcome of `(G, S)` if it is the
outcome induced by some Bayes correlated equilibrium of `(G, S)`: there is a decision rule `σ`,
obedient for `(G, S)`, with `ν(a | θ) = ∑_t σ(a | t, θ) π(t | θ)` for every state `θ` and action
profile `a`, where `π` is the signal distribution of `S`.

Source: D. Bergemann and S. Morris, *Bayes correlated equilibrium and the comparison of
information structures in games*, Cowles Foundation Discussion Paper No. 1909RRR, revised April
2015, Section 4, after equation (12). -/
def IsBayesCorrelatedEquilibriumOutcome (G : BasicGame ι A Θ) (S : InformationStructure ι T Θ)
    (ν : Θ → (∀ i, A i) → ℝ) : Prop :=
  ∃ σ : DecisionRule ι A T Θ, IsBayesCorrelatedEquilibrium G S σ ∧ σ.outcome S = ν

omit [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (T i)] [Fintype Θ] in
-- The outcome induced by a decision rule is nonnegative.
theorem DecisionRule.outcome_nonneg (S : InformationStructure ι T Θ) (σ : DecisionRule ι A T Θ)
    (θ : Θ) (a : ∀ i, A i) : 0 ≤ σ.outcome S θ a :=
  sum_nonneg fun t _ => mul_nonneg (σ.prob_nonneg t θ a) (S.signal_nonneg θ t)

omit [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (T i)] [Fintype Θ] in
-- In each state, the outcome induced by a decision rule sums to `1` over the action profiles.
theorem DecisionRule.sum_outcome (S : InformationStructure ι T Θ) (σ : DecisionRule ι A T Θ)
    (θ : Θ) : ∑ a, σ.outcome S θ a = 1 := by
  simp only [DecisionRule.outcome]
  rw [sum_comm]
  simp only [← sum_mul, σ.sum_prob, one_mul, S.sum_signal]

end MathlibExt.GameTheory.BayesCorrelatedEquilibrium
