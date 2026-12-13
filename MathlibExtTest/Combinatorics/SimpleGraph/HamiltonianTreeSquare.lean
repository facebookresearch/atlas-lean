/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.HamiltonianTreeSquare
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.Hasse

open SimpleGraph SimpleGraph.TreeSquare

-- Three centers, with two leaves at each end and one at the middle. The middle block
-- is traversed on the return rail, while the two end blocks are traversed going out.
private def branch (i j : Fin 8) := (i = 0 ∧ (j = 1 ∨ j = 3 ∨ j = 4)) ∨
  (i = 1 ∧ (j = 2 ∨ j = 5)) ∨ (i = 2 ∧ (j = 6 ∨ j = 7))
private instance : DecidableRel branch := fun i j => inferInstanceAs (Decidable
  ((i = 0 ∧ (j = 1 ∨ j = 3 ∨ j = 4)) ∨ (i = 1 ∧ (j = 2 ∨ j = 5)) ∨ (i = 2 ∧ (j = 6 ∨ j = 7))))
private abbrev tree := fromRel branch
private instance : DecidableRel tree.Adj := fun i j => inferInstanceAs
  (Decidable (i ≠ j ∧ (branch i j ∨ branch j i)))
private def all8 : List (Fin 8) := [0, 1, 2, 3, 4, 5, 6, 7]
private def cycle8 : List (Fin 8) := [0, 3, 4, 1, 6, 7, 2, 5, 0]
private lemma isTree : tree.IsTree := isTree_iff_connected_and_card.mpr ⟨by decide +kernel, by
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; decide +kernel⟩

example : checkSpine tree [0, 1, 2] = true ∧ tour tree [0, 1, 2] all8 = cycle8 ∧
    checkTour tree cycle8 = true ∧ checkSpine tree [0, 2, 1] = false := by decide +kernel
example : tree.square.IsHamiltonian := (hamiltonian_iff tree isTree (by decide)).mpr
  ⟨[0, 1, 2], (checkSpine_spec tree [0, 1, 2]).mp (by decide +kernel)⟩
example : solve tree all8 = some cycle8 := by decide +kernel

-- One nonleaf center suffices for the three-vertex path. Four spine vertices exercise
-- the even case and the empty leaf blocks at the internal spine positions.
example : checkSpine (pathGraph 3) [1] = true ∧ checkTour (pathGraph 3) [1, 0, 2, 1] = true := by
  decide +kernel
example : checkTour (pathGraph 6) (tour (pathGraph 6) [1, 2, 3, 4] (List.finRange 6)) = true := by
  decide +kernel

-- A proper sublist can contain the entire spine but omit every leaf. The generator may
-- then return a list that the verifier rejects.
example : solve tree [0, 1, 2] = some [0, 1, 2, 0] ∧ checkTour tree [0, 1, 2, 0] = false := by
  decide +kernel

-- Reject the seven-vertex once-subdivided claw, even though every branch is short.
private theorem obstructionTree : fork.IsTree := isTree_iff_connected_and_card.mpr
  ⟨by decide +kernel, by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; decide +kernel⟩
example : branches fork none = 3 ∧ ¬fork.square.IsHamiltonian := by
  refine ⟨by decide +kernel, fun ham => ?_⟩
  have small := (branch_test fork obstructionTree (by decide)).mpr ham none
  exact (by decide +kernel : ¬branches fork none ≤ 2) small

-- Mathlib's Hamiltonicity convention makes a singleton Hamiltonian but not a two-vertex
-- tree. The ≥3 hypothesis is needed for the nondegenerate cyclic-list construction.
example : (pathGraph 1).square.IsHamiltonian := IsHamiltonian.of_card_eq_one (by decide)
example : ¬(pathGraph 2).square.IsHamiltonian := not_isHamiltonian_of_card_eq_two (by decide)
