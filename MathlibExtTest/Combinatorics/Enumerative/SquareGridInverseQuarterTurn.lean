/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SquareGridInverseQuarterTurn
import Mathlib.Tactic.FinCases

open MetaMathlibExt

private abbrev swapTiles : Equiv.Perm (Fin 2) := Equiv.swap 0 1

-- Model the paper's inverse turn directly so the finite checks need no ATLAS definitions.
private abbrev inverseCell (c : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 := (c.2, -1 - c.1)

example : inverseCell (0, 0) = (0, 1) ∧ inverseCell (0, 1) = (1, 1) ∧
    inverseCell (1, 1) = (1, 0) ∧ inverseCell (1, 0) = (0, 0) := by decide

-- Enumerate all assignments independently: the design swap admits two alternating tilings.
private theorem inverseCount_two :
    (Finset.univ.filter fun F : ZMod 2 × ZMod 2 → Fin 2 =>
      ∀ c, F (inverseCell c) = swapTiles (F c)).card = 2 := by decide +kernel

-- Compare the public count on the same board with the independently enumerated count.
example : fixedTilingCount (cellR3 2) swapTiles =
    (Finset.univ.filter fun F : ZMod 2 × ZMod 2 → Fin 2 =>
      ∀ c, F (inverseCell c) = swapTiles (F c)).card := by
  rw [inverseCount_two]
  have hσ : swapTiles ^ 4 = 1 := by
    ext i
    fin_cases i <;> decide
  simpa using squareGrid_r3_even 2 swapTiles hσ (by decide)

-- With no designs even a single cell cannot be tiled.
example : fixedTilingCount (cellR3 2) (1 : Equiv.Perm Empty) = 0 := by
  simpa using squareGrid_r3_even 2 (1 : Equiv.Perm Empty) (by simp) (by decide)
