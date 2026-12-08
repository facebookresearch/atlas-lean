/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PenultsOfTak

open MetaMathlibExt

-- The entire middle row is a road. Bits 10 through 14 are occupied.
example : takHasRoad ({(2, 0), (2, 1), (2, 2), (2, 3), (2, 4)} : Finset (Fin 5 × Fin 5)) := by
  rw [takHasRoad_iff_five_bitboard 0x7c00 _ (by decide +kernel)]
  decide +kernel

-- The transition from bit 4 to bit 5 crosses a row boundary, not an edge of the grid.
example : ¬ takHasRoad ({(0, 4), (1, 0), (1, 1), (1, 2), (1, 3)} : Finset (Fin 5 × Fin 5)) := by
  rw [takHasRoad_iff_five_bitboard 0x1f0 _ (by decide +kernel)]
  decide +kernel

-- The center followed by a corner and its mirror leaves no road.
example : ¬ takHasRoad ({(2, 2), (0, 0), (4, 4)} : Finset (Fin 5 × Fin 5)) := by
  rw [takHasRoad_iff_five_bitboard 0x1001001 _ (by decide +kernel)]
  decide +kernel

-- After the opponent plays (0, 0), completing the first row at (0, 4) wins.
-- Blindly playing the actual mirror (4, 4) would leave that completion to the opponent.
private def beforeReply : Finset (Fin 5 × Fin 5) :=
  {(0, 0), (0, 1), (0, 2), (0, 3), (2, 2), (4, 1), (4, 2), (4, 3)}

example : ¬ takHasRoad beforeReply := by
  rw [takHasRoad_iff_five_bitboard 0xe0100f _ (by decide +kernel)]
  decide +kernel

example : takHasRoad (insert (0, 4) beforeReply) :=
  takHasRoad_of_full_row 0 (by decide +kernel)

example : ¬ takHasRoad (insert (4, 4) beforeReply) := by
  rw [takHasRoad_iff_five_bitboard 0x1e0100f _ (by decide +kernel)]
  decide +kernel

example : placementFirstPlayerWins takHasRoad (∅ : Finset (Fin 5 × Fin 5)) :=
  impartialTak_five_firstPlayerWins
