/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.RectangularGridHalfTurnOdd
import MathlibExt.Combinatorics.Enumerative.ThreeCellRowHalfTurn

/-! # Regression tests for half-turn tilings of odd-area rectangular grids -/

open MetaMathlibExt

-- Independently enumerate the row. The left endpoint has three choices, the right endpoint is
-- determined by the swap, and only design 2 can occupy the middle cell.
example : fixedTilingCount (cellR2 1 3) (Equiv.swap (0 : Fin 3) 1) = 3 := by
  rw [fixedTilingCount_cellR2_one_three_eq_card]
  decide

-- If both designs are swapped, none can occupy the middle cell.
example : fixedTilingCount (cellR2 1 3) (Equiv.swap (0 : Fin 2) 1) = 0 := by
  rw [fixedTilingCount_cellR2_one_three_eq_card]
  decide

-- A three-cycle on designs 0, 1, 2 leaves only design 3 available at the centre and endpoints.
example : fixedTilingCount (cellR2 1 3)
    (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2) = 1 := by
  rw [fixedTilingCount_cellR2_one_three_eq_card]
  decide

-- The closed formula has one factor of 3 for the single pair and retains the fixed-design count.
example : fixedTilingCount (cellR2 1 3) (Equiv.swap (0 : Fin 3) 1) =
    3 * tileFixedCount (Equiv.swap (0 : Fin 3) 1) 1 := by
  rw [rectangularGrid_r2_odd 1 3 _ (by simp [sq]) (by decide), Fintype.card_fin]
  rfl
