/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SquareGridInverseQuarterTurn
import Mathlib.Tactic.FinCases

open MetaMathlibExt MathlibExt.Combinatorics.Enumerative.SquareGridInverseQuarterTurn

private abbrev swapTiles : Equiv.Perm (Fin 2) := Equiv.swap 0 1

-- On the smallest positive even board, the four cells make one cycle.
example : cellR3 2 (0, 0) = (0, 1) ∧ cellR3 2 (0, 1) = (1, 1) ∧
    cellR3 2 (1, 1) = (1, 0) ∧ cellR3 2 (1, 0) = (0, 0) := by
  simp only [cellR3_apply]
  decide

-- Enumerate assignments independently: for a swap there are two alternating assignments.
example : fixedTilingCount (cellR3 2) swapTiles = 2 := by
  have h : cellR3 2 = fun c => (c.2, -1 - c.1) := funext (cellR3_apply 2)
  rw [fixedTilingCount_eq_card_filter, h]
  decide +kernel

-- With no designs, even the smallest board admits no assignment.
example : fixedTilingCount (cellR3 2) (1 : Equiv.Perm Empty) = 0 := by
  rw [fixedTilingCount_eq_card_filter, ← Fintype.card_subtype]
  exact Fintype.card_eq_zero

example : (Fintype.card (Fin 2)) ^ (2 ^ 2 / 4) = 2 := by decide
example : (Fintype.card Empty) ^ (2 ^ 2 / 4) = 0 := by decide

example : fixedTilingCount (cellR3 2) swapTiles = 2 := by
  have hσ : swapTiles ^ 4 = 1 := by
    ext i
    fin_cases i <;> decide
  simpa using squareGrid_r3_even 2 swapTiles hσ (by decide)
