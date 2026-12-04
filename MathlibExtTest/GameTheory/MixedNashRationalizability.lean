/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MixedNashRationalizability
import MathlibExt.GameTheory.MatchingPennies

/-!
# Tests for mixed Nash supports and rationalizability

Matching pennies has no pure Nash equilibrium, and its unique mixed equilibrium plays each side
with probability `1/2`. Every action is in that support, so every action is rationalizable, and no
legal schedule of strict deletion by mixtures deletes anything.
-/

open MathlibExt.GameTheory MathlibExt.GameTheory.StrategicGame MathlibExt.GameTheory.MixedNashExistence
open Convexity

namespace MixedNashRationalizabilityTest

/-- Generic client: an equilibrium support action survives every reachable restriction and is
a best reply among all actions to the opponents' product belief. -/
example {ι : Type*} {S : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ j, Fintype (S j)]
    (G : StrategicGame ι S) (σ : ∀ j, StdSimplex ℝ (S j)) (h : IsMixedNash G.payoff σ)
    (X : ∀ j, Set (S j)) (hX : Relation.ReflTransGen G.IsStrictDeletionStep ⊤ X)
    (hterm : G.IsStrictDeletionTerminal X) (i : ι) (a : S i) (ha : (σ i).weights a ≠ 0) :
    a ∈ X i ∧ a ∈ G.rationalizableSet i ∧
      G.IsBestReplyToBelief i (productBelief σ i) Set.univ a ∧
      IsMixedSupportedIn (σ i) (X i) := by
  refine ⟨G.mem_of_reflTransGen_of_isMixedNash h hX ha, ?_,
    G.isBestReplyToBelief_productBelief_of_isMixedNash h ha,
    G.isMixedSupportedIn_of_reflTransGen_of_isMixedNash h hX i⟩
  rw [← G.eq_rationalizableSet_of_isStrictDeletionTerminal hX hterm]
  exact G.mem_of_reflTransGen_of_isMixedNash h hX ha

/-- The product belief only sees the opponents' strategies. -/
example {ι : Type*} {S : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ j, Fintype (S j)]
    (σ : ∀ j, StdSimplex ℝ (S j)) (i : ι) (q : StdSimplex ℝ (S i)) :
    productBelief (Function.update σ i q) i = productBelief σ i :=
  productBelief_update σ i q

/-- In matching pennies every action is rationalizable. -/
theorem matchingPennies_rationalizable (i : Fin 2) (b : Bool) :
    matchingPennies.IsRationalizable i b := by
  obtain ⟨-, -, ⟨σ, hσ, -⟩, hchar⟩ := matchingPennies_no_pure_nash_unique_mixed_nash
  refine matchingPennies.isRationalizable_of_isMixedNash hσ ?_
  rw [(hchar σ).mp hσ i b]
  norm_num

/-- In matching pennies every legal strict-deletion schedule keeps every action. -/
theorem matchingPennies_reach_eq_top {X : ∀ _ : Fin 2, Set Bool}
    (hX : Relation.ReflTransGen matchingPennies.IsStrictDeletionStep ⊤ X) : X = ⊤ :=
  top_le_iff.mp fun i b _ ↦
    matchingPennies.rationalizableSet_le_of_reflTransGen hX i (matchingPennies_rationalizable i b)

/-- So the whole game is already terminal. -/
example : matchingPennies.IsStrictDeletionTerminal ⊤ := by
  have := matchingPennies.reflTransGen_rationalizableSet
  have heq : matchingPennies.rationalizableSet = ⊤ := matchingPennies_reach_eq_top this.1
  rw [← heq]
  exact this.2

end MixedNashRationalizabilityTest
