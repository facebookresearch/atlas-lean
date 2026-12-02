/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SquareTorusQuarterTurnEven

/-! # Checks of the even square torus quarter-turn count -/

open MetaMathlibExt

private def swapTiles : Equiv.Perm (Fin 4) := Equiv.swap 0 1

-- Shift (0,0) gives one four-cycle: every tile is a valid starting choice.
example : fixedTilingCount (fun c => cellR 2 (c.1 + 0, c.2 + 0)) swapTiles = 4 := by
  rw [fixedTilingCount_shiftedQuarterTurn_eq_card_filter]
  decide +kernel

-- Shift (1,0) gives two fixed cells and one two-cycle: 2² × 4 = 16 choices.
example : fixedTilingCount (fun c => cellR 2 (c.1 + 1, c.2 + 0)) swapTiles = 16 := by
  rw [fixedTilingCount_shiftedQuarterTurn_eq_card_filter]
  decide +kernel

-- A client can apply the shift-sum theorem without exposing any counting definitions.
example : 2 * torusShiftSum 2 2 (cellR 2) swapTiles =
    4 * (4 + tileFixedCount swapTiles 1 ^ 2 * tileFixedCount swapTiles 2) := by
  have h : swapTiles ^ 4 = 1 := by decide +kernel
  simpa using squareTorus_r_even 2 swapTiles h (by decide)
