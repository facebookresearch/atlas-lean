/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PrincessRosesHelper

open MetaMathlibExt MetaMathlibExt.SpragueGrundy

-- The gap between the two smallest piles can be positive even for an empty helper board.
example (n : ℕ) : Equiv (princessRoses ![n, n, n, 0]) (princessRosesHelper (0, 0, 0)) := by
  simpa using princessRoses_equiv_princessRosesHelper n n n 0 le_rfl le_rfl (Nat.zero_le _)

-- Equal upper helper coordinates forbid the move lowering the last coordinate alone.
-- Lowering the smallest pile alone can still change all three coordinates.
example : (1, 2, 2) ∈ princessRosesHelperMoves (2, 3, 3) ∧
    (2, 3, 2) ∉ princessRosesHelperMoves (2, 3, 3) := by
  simp [mem_princessRosesHelperMoves, mem_princessRosesHelperMoveList]

-- With enough separation all seven moves are legal, including the two size-two decrements.
example : princessRosesHelperMoves (2, 4, 6) =
    {(1, 3, 5), (1, 4, 6), (1, 2, 5), (1, 3, 4), (2, 3, 6), (2, 3, 5), (2, 4, 5)} := by
  apply Finset.ext
  rintro ⟨x, y, z⟩
  rw [mem_princessRosesHelperMoves, mem_princessRosesHelperMoveList]
  simp only [Prod.mk.injEq, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, hy, hz, _, _, h | h | h | h | h | h | h⟩
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> decide

-- Compute the entire game below (0, 0, 2): the only line has two moves, so the start loses.
example : princessRosesHelperMoves (0, 0, 2) = {(0, 0, 1)} ∧
    princessRosesHelperMoves (0, 0, 1) = {(0, 0, 0)} ∧
    princessRosesHelperMoves (0, 0, 0) = ∅ := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Finset.ext <;> rintro ⟨x, y, z⟩ <;>
    simp [mem_princessRosesHelperMoves, mem_princessRosesHelperMoveList] <;> omega

-- Both moves with a size-two decrement can reach an even position at the boundary.
example : (0, 0, 2) ∈ princessRosesHelperMoves (1, 2, 3) ∧
    (0, 0, 0) ∈ princessRosesHelperMoves (1, 1, 2) := by
  simp [mem_princessRosesHelperMoves, mem_princessRosesHelperMoveList]

example : Equiv (princessRosesHelper (0, 0, 2)) (nimHeap 0) :=
  (princessRosesHelper_equiv_nimHeap_zero_iff 0 0 2 (by decide) (by decide)).2 (by decide)

example : ¬ Equiv (princessRosesHelper (1, 2, 3)) (nimHeap 0) :=
  fun h => (by decide : ¬ Even (1 : ℕ))
    ((princessRosesHelper_equiv_nimHeap_zero_iff 1 2 3 (by decide) (by decide)).1 h).1
