/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import MathlibExt.GameTheory.DominantStrategy
public import MathlibExt.GameTheory.StrategicGame

/-!
# Wanted: strict, weak and ε-strict dominance by mixed strategies

The game has finitely many players and finite strategy sets, nonempty by
`StrategicGame.strategy_nonempty`. Cost is the negative of payoff. A mixed strategy is a
`StdSimplex ℝ (S i)`, whose nonnegative weights sum to one.

Only opponents' strategies are constrained by `R`; neither `a` nor the support of `q` is
required to lie in `R i`. The default `R j = Set.univ` gives unrestricted domination.
With no admissible opponent profile, strict and ε-strict domination hold vacuously, while
weak domination fails. The margin `ε` is any real number; positive `ε` ensures strict improvement.
-/

@[expose] public section

namespace MathlibExt.GameTheory.MixedStrategyDominanceWanted

open Convexity
open scoped BigOperators

/-- Strict mixed domination means lower expected cost at every admissible opponent profile. -/
def IsStrictlyDominatedByMixed {ι : Type*} {S : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ j, Fintype (S j)]
    (G : StrategicGame ι S) (i : ι) (a : S i) (q : StdSimplex ℝ (S i))
    (R : ∀ j, Set (S j) := fun _ ↦ Set.univ) : Prop :=
  ∀ σ : ∀ j, S j, (∀ j ∈ Finset.univ.erase i, σ j ∈ R j) →
    (∑ b, q.weights b * (-G.payoff i (Function.update σ i b))) <
      -G.payoff i (Function.update σ i a)

/-- Weak mixed domination means no higher expected cost everywhere, and lower cost somewhere. -/
def IsWeaklyDominatedByMixed {ι : Type*} {S : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ j, Fintype (S j)]
    (G : StrategicGame ι S) (i : ι) (a : S i) (q : StdSimplex ℝ (S i))
    (R : ∀ j, Set (S j) := fun _ ↦ Set.univ) : Prop :=
  (∀ σ : ∀ j, S j, (∀ j ∈ Finset.univ.erase i, σ j ∈ R j) →
    (∑ b, q.weights b * (-G.payoff i (Function.update σ i b))) ≤
      -G.payoff i (Function.update σ i a)) ∧
  (∃ σ : ∀ j, S j, (∀ j ∈ Finset.univ.erase i, σ j ∈ R j) ∧
    (∑ b, q.weights b * (-G.payoff i (Function.update σ i b))) <
      -G.payoff i (Function.update σ i a))

/-- ε-strict mixed domination means expected cost plus `ε` is at most the pure cost everywhere. -/
def IsEpsilonStrictlyDominatedByMixed {ι : Type*} {S : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ j, Fintype (S j)]
    (G : StrategicGame ι S) (i : ι) (a : S i) (q : StdSimplex ℝ (S i)) (ε : ℝ)
    (R : ∀ j, Set (S j) := fun _ ↦ Set.univ) : Prop :=
  ∀ σ : ∀ j, S j, (∀ j ∈ Finset.univ.erase i, σ j ∈ R j) →
    (∑ b, q.weights b * (-G.payoff i (Function.update σ i b))) + ε ≤
      -G.payoff i (Function.update σ i a)

/-- **Pure domination is mixed domination by a point mass.** The three predicates above
formalize strict, weak and ε-strict domination in a finite cost-minimization game. For
`q = StdSimplex.single b`, they specialize to the corresponding comparisons with the pure
strategy `b`, including weak domination's strict witness. The same specialization holds
relative to arbitrary opponent restrictions `R`; the unrestricted case takes every `R j`
to be `Set.univ`. Finiteness is explicit, and nonemptiness is supplied by `G`.

Source: Eva Tardos and Vijay V. Vazirani, "Basic Solution Concepts and Computational Issues",
in Noam Nisan, Tim Roughgarden, Eva Tardos and Vijay V. Vazirani (eds.), *Algorithmic Game
Theory*, Cambridge University Press, 2007, §§1.3.1 and 1.3.4. The uniform margin and opponent
restrictions are the refinements of the mixed-domination definition stated here. -/
theorem_wanted isDominatedByMixed_single_iff {ι : Type*} {S : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ j, Fintype (S j)]
    (G : StrategicGame ι S) (i : ι) (a b : S i) (ε : ℝ)
    (R : ∀ j, Set (S j) := fun _ ↦ Set.univ) :
    (IsStrictlyDominatedByMixed G i a (StdSimplex.single b) R ↔
      ∀ σ : ∀ j, S j, (∀ j ∈ Finset.univ.erase i, σ j ∈ R j) →
        -G.payoff i (Function.update σ i b) < -G.payoff i (Function.update σ i a)) ∧
    (IsWeaklyDominatedByMixed G i a (StdSimplex.single b) R ↔
      (∀ σ : ∀ j, S j, (∀ j ∈ Finset.univ.erase i, σ j ∈ R j) →
        -G.payoff i (Function.update σ i b) ≤ -G.payoff i (Function.update σ i a)) ∧
      (∃ σ : ∀ j, S j, (∀ j ∈ Finset.univ.erase i, σ j ∈ R j) ∧
        -G.payoff i (Function.update σ i b) < -G.payoff i (Function.update σ i a))) ∧
    (IsEpsilonStrictlyDominatedByMixed G i a (StdSimplex.single b) ε R ↔
      ∀ σ : ∀ j, S j, (∀ j ∈ Finset.univ.erase i, σ j ∈ R j) →
        -G.payoff i (Function.update σ i b) + ε ≤ -G.payoff i (Function.update σ i a))

end MathlibExt.GameTheory.MixedStrategyDominanceWanted
