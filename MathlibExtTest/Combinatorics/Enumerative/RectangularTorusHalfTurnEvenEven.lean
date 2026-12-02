/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.RectangularTorusHalfTurnEvenEven
import MathlibExt.Combinatorics.Enumerative.TorusHalfTurnEnumeration

/-! # Tests for half-turn fixed tilings of even-by-even rectangular tori -/

open MetaMathlibExt

-- Three shifts on a 2 × 2 board give two cell pairs each, allowing 4 tilings per shift.
-- The fourth shift fixes all cells, so all 16 tilings are valid for the identity permutation.
example : torusShiftSum 2 2 (cellR2 2 2) (1 : Equiv.Perm (Fin 2)) = 28 := by
  rw [torusShiftSum_cellR2_eq_sum_card_filter]
  decide +kernel

-- With two exchanged designs, the three paired shifts still contribute 4 tilings each,
-- but no tiling is allowed for the shift fixing all cells.
example : torusShiftSum 2 2 (cellR2 2 2) (Equiv.swap (0 : Fin 2) 1) = 12 := by
  rw [torusShiftSum_cellR2_eq_sum_card_filter]
  decide +kernel

-- A client uses the formula on a nonsquare board, where both exponents are positive.
example : 4 * torusShiftSum 2 4 (cellR2 2 4) (Equiv.swap (0 : Fin 3) 1) =
    8 * (3 * 3 ^ 4 + 3 ^ 2 * tileFixedCount (Equiv.swap (0 : Fin 3) 1) 1 ^ 4) := by
  rw [rectangularTorus_r2_even_even 2 4 _ (by simp [sq]) (by decide) (by decide)]
  simp only [Fintype.card_fin]
