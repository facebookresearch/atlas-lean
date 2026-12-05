/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.RectangularTorusHalfTurnOddOdd
import MathlibExt.Combinatorics.Enumerative.TorusHalfTurnEnumeration

/-! # Checks of the odd-by-odd torus half-turn count -/

open MetaMathlibExt

-- Each of the three vertical shifts has one fixed cell (one fixed design) and one pair
-- (three choices). Check the sum by enumeration and by the formula, respectively.
example : torusShiftSum 1 3 (cellR2 1 3) (Equiv.swap (0 : Fin 3) 1) = 9 := by
  rw [torusShiftSum_cellR2_eq_sum_card_filter]
  decide +kernel

example : torusShiftSum 1 3 (cellR2 1 3) (Equiv.swap (0 : Fin 3) 1) = 9 := by
  rw [rectangularTorus_r2_odd_odd 1 3 _ (by simp [sq]) (by decide) (by decide)]
  have ht : tileFixedCount (Equiv.swap (0 : Fin 3) 1) 1 = 1 := by decide +kernel
  rw [ht, Fintype.card_fin]
  decide

-- Each horizontal shift has a fixed cell but the tile swap has no fixed designs.
example : torusShiftSum 3 1 (cellR2 3 1) (Equiv.swap (0 : Fin 2) 1) = 0 := by
  rw [torusShiftSum_cellR2_eq_sum_card_filter]
  decide +kernel

example : torusShiftSum 3 1 (cellR2 3 1) (Equiv.swap (0 : Fin 2) 1) = 0 := by
  rw [rectangularTorus_r2_odd_odd 3 1 _ (by simp [sq]) (by decide) (by decide)]
  have ht : tileFixedCount (Equiv.swap (0 : Fin 2) 1) 1 = 0 := by decide +kernel
  rw [ht, Nat.mul_zero]

-- A singleton board has one shift and no two-cycles.
example : torusShiftSum 1 1 (cellR2 1 1) (1 : Equiv.Perm (Fin 2)) = 2 := by
  rw [rectangularTorus_r2_odd_odd 1 1 _ (by simp) (by decide) (by decide)]
  have ht : tileFixedCount (1 : Equiv.Perm (Fin 2)) 1 = 2 := by decide +kernel
  rw [ht, Fintype.card_fin]
  decide
