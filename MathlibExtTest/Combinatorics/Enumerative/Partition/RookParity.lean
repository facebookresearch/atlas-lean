/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.RookParity

/-! # The rank-three staircase as a client of the rook-parity API -/

namespace MetaMathlibExt

open maxRookPartitionCount_three_genFun (hasStaircase le_rook_iff_staircase)

-- Durfee arms [1, 0] give the self-conjugate diagram with row lengths [3, 2, 1].
private abbrev stairBoard := RookParity.shape [1, 0] (by simp [List.sortedGE_iff_pairwise])

private theorem stairBoard_card : stairBoard.card = 6 := by
  rw [RookParity.card_shape]
  decide

private theorem stairBoard_three : hasStaircase 3 stairBoard := by
  intro i j hij
  have cases' : (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 0) := by omega
  rcases cases' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rw [RookParity.mem_shape] <;> decide

private theorem stairBoard_not_four : ¬hasStaircase 4 stairBoard := by
  have hmiss : (0, 3) ∉ stairBoard := by
    rw [RookParity.mem_shape]
    decide
  exact fun h => hmiss (h 0 3 rfl)

private def stairDiagram : RookParity.Diagram 3 6 :=
  ⟨stairBoard, stairBoard_card, by
    have hlo := (le_rook_iff_staircase stairBoard 3).2 stairBoard_three
    have hhi := mt (le_rook_iff_staircase stairBoard 4).1 stairBoard_not_four
    omega⟩

example : stairDiagram ∈ RookParity.FixedDiagram 3 6 :=
  (RookParity.fixed_iff _).2 (RookParity.shape_transpose _ _)

example : RookParity.transposeDiagram 3 6 stairDiagram = stairDiagram :=
  (RookParity.fixed_iff _).2 (RookParity.shape_transpose _ _)

end MetaMathlibExt
