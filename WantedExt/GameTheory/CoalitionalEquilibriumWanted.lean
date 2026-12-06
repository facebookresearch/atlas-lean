/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Card
public import MathlibExt.GameTheory.PotentialGames
public import MathlibExt.GameTheory.StrategicGame

@[expose] public section

namespace MathlibExt.GameTheory.CoalitionalEquilibriumWanted

/-- No nonempty coalition can strictly lower every member's cost by changing
only its members' strategies. -/
def IsStrongEquilibrium {ι : Type*} {S : ι → Type*}
    (c : ι → (∀ i, S i) → ℝ) (s : ∀ i, S i) : Prop :=
  ∀ (C : Set ι), C.Nonempty → ∀ t : (∀ i, S i),
    (∀ i ∉ C, t i = s i) → ¬ ∀ i ∈ C, c i t < c i s

/-- No nonempty coalition can weakly lower every member's cost and strictly
lower at least one member's cost by changing only its members' strategies. -/
def IsStrongNashEquilibrium {ι : Type*} {S : ι → Type*}
    (c : ι → (∀ i, S i) → ℝ) (s : ∀ i, S i) : Prop :=
  ∀ (C : Set ι), C.Nonempty → ∀ t : (∀ i, S i),
    (∀ i ∉ C, t i = s i) →
      ¬ ((∀ i ∈ C, c i t ≤ c i s) ∧ ∃ i ∈ C, c i t < c i s)

/-- No nonempty coalition of at most `k` players can strictly lower every
member's cost by changing only its members' strategies. -/
def IsKResilient {ι : Type*} {S : ι → Type*}
    (k : ℕ) (c : ι → (∀ i, S i) → ℝ) (s : ∀ i, S i) : Prop :=
  ∀ (C : Finset ι), C.Nonempty → C.card ≤ k → ∀ t : (∀ i, S i),
    (∀ i ∉ C, t i = s i) → ¬ ∀ i ∈ C, c i t < c i s

/-- Strong Nash equilibrium implies strong equilibrium; both imply pure Nash
 equilibrium. Strong equilibrium implies `k`-resilience for every natural `k`,
 and `1`-resilience is equivalent to pure Nash equilibrium.

 Costs are the negatives of the strategic game's payoffs. Players and each
 strategy type are finite, as required by `IsPureNash`; strategy nonemptiness
 comes from `G`. Any real cost function is represented by taking its negative
 as the payoff. The size-bounded condition is vacuous at `k = 0`; for `k ≥ 1`
 it agrees with the source's `k`-strong equilibrium condition.

 Sources: Amir Epstein, Michal Feldman and Yishay Mansour, *Strong Equilibrium
 in Cost Sharing Connection Games*, Games and Economic Behavior 67(1) (2009),
 51–68, §2.1; Tim Roughgarden, *CS364A: Algorithmic Game Theory*, Fall 2013,
 Lecture 15, Definition 3.1. -/
theorem_wanted coalitionalEquilibrium_relations
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (G : StrategicGame ι S) (s : ∀ i, S i) :
    letI : ∀ i, Nonempty (S i) := G.strategy_nonempty
    let c : ι → (∀ i, S i) → ℝ := fun i t => -G.payoff i t
    (IsStrongNashEquilibrium c s → IsStrongEquilibrium c s) ∧
    (IsStrongEquilibrium c s → _root_.IsPureNash c s) ∧
    (IsStrongNashEquilibrium c s → _root_.IsPureNash c s) ∧
    (IsStrongEquilibrium c s → ∀ k : ℕ, IsKResilient k c s) ∧
    (IsKResilient 1 c s ↔ _root_.IsPureNash c s)

end MathlibExt.GameTheory.CoalitionalEquilibriumWanted
