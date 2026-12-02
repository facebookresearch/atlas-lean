/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SquareTorusHalfTurnOdd
import MathlibExt.Combinatorics.Enumerative.TorusHalfTurnEnumeration

/-! # Checks of the odd square torus half-turn count -/

open MetaMathlibExt

-- The unique cell and shift give two fixed tilings when both designs are fixed.
example : torusShiftSum 1 1 (cellR2 1 1) (1 : Equiv.Perm (Fin 2)) = 2 ∧
    (1 : ℕ) ^ 2 * Fintype.card (Fin 2) ^ (((1 : ℕ) ^ 2 - 1) / 2) *
      tileFixedCount (1 : Equiv.Perm (Fin 2)) 1 = 2 := by
  constructor
  · rw [torusShiftSum_cellR2_eq_sum_card_filter]
    decide +kernel
  · decide +kernel

-- If the designs are swapped, neither design can be used on the fixed cell.
example : torusShiftSum 1 1 (cellR2 1 1) (Equiv.swap (0 : Fin 2) 1) = 0 ∧
    (1 : ℕ) ^ 2 * Fintype.card (Fin 2) ^ (((1 : ℕ) ^ 2 - 1) / 2) *
      tileFixedCount (Equiv.swap (0 : Fin 2) 1) 1 = 0 := by
  constructor
  · rw [torusShiftSum_cellR2_eq_sum_card_filter]
    decide +kernel
  · decide +kernel

-- A client can also use the general theorem before computing any design counts.
example : torusShiftSum 1 1 (cellR2 1 1) (Equiv.swap (0 : Fin 2) 1) =
    tileFixedCount (Equiv.swap (0 : Fin 2) 1) 1 := by
  simpa using
    SquareTorusHalfTurnOdd.squareTorus_r2_odd 1 (Equiv.swap (0 : Fin 2) 1) (by simp [sq]) (by decide)
