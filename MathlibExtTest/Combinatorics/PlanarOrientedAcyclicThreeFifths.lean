/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PlanarOrientedAcyclicThreeFifths

/-! # Acyclicity checks for the three-fifths conjecture -/

namespace MathlibExtTest.Combinatorics.PlanarOrientedAcyclicThreeFifths

open MathlibExt.Combinatorics.PlanarOrientedAcyclicThreeFifthsWanted

private def triangle : Digraph (Fin 3) := ⟨fun i j => j = i + 1⟩

-- A loopless orientation can still induce a positive-length closed walk.
example : IsOriented triangle ∧ ¬ IsAcyclicInduced triangle Finset.univ := by
  constructor
  · unfold IsOriented triangle
    decide
  · intro h
    apply h 0
    have step (i j : Fin 3) (hij : j = i + 1) : inducedRelation triangle Finset.univ i j :=
      ⟨Finset.mem_univ _, Finset.mem_univ _, hij⟩
    exact ((Relation.TransGen.single (step 0 1 rfl)).tail (step 1 2 rfl)).tail (step 2 0 rfl)

-- Removing one triangle vertex leaves an acyclic induced edge, not a reflexive closure.
example : IsAcyclicInduced triangle {0, 1} := by
  have step : ∀ i j : Fin 3, i ∈ ({0, 1} : Finset _) → j ∈ ({0, 1} : Finset _) →
      j = i + 1 → i < j := by decide
  have inc {a b} (h : Relation.TransGen (inducedRelation triangle {0, 1}) a b) : a < b := by
    induction h with
    | single h => exact step _ _ h.1 h.2.1 h.2.2
    | tail _ h ih => exact ih.trans (step _ _ h.1 h.2.1 h.2.2)
  exact fun i h => lt_irrefl i (inc h)

/--
info: 'MathlibExt.Combinatorics.PlanarOrientedAcyclicThreeFifthsWanted.conjecture_refuted'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms conjecture_refuted

end MathlibExtTest.Combinatorics.PlanarOrientedAcyclicThreeFifths
