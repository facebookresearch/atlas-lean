/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SquareGridQuarterTurnOdd
import Mathlib.Tactic.FinCases

/-! # Regression tests for odd square-grid quarter-turn counts -/

namespace MetaMathlibExt

private theorem swap_pow_four {T : Type*} [DecidableEq T] (a b : T) :
    Equiv.swap a b ^ 4 = 1 := by
  have hs : Equiv.swap a b ^ 2 = 1 := by rw [pow_two, Equiv.swap_mul_self]
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hs, one_pow]

-- A swapped pair cannot supply a fixed tile for the center, even on the one-cell board.
example : fixedTilingCount (cellR 1) (Equiv.swap (0 : Fin 2) 1) = 0 := by
  rw [squareGrid_r_odd 1 _ (swap_pow_four _ _) (by decide)]
  decide +kernel

example : fixedTilingCount (cellR3 1) (Equiv.swap (0 : Fin 2) 1) = 0 := by
  rw [squareGrid_r3_odd 1 _ (swap_pow_four _ _) (by decide)]
  decide +kernel

-- The third tile is fixed at the center, and the two four-cycles have independent choices.
example : fixedTilingCount (cellR 3) (Equiv.swap (0 : Fin 3) 1) = 9 := by
  rw [squareGrid_r_odd 3 _ (swap_pow_four _ _) (by decide)]
  decide +kernel

example : fixedTilingCount (cellR3 3) (Equiv.swap (0 : Fin 3) 1) = 9 := by
  rw [squareGrid_r3_odd 3 _ (swap_pow_four _ _) (by decide)]
  decide +kernel

private def fourCycle : Equiv.Perm (Fin 5) :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3

private theorem fourCycle_pow_four : fourCycle ^ 4 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> decide +kernel

example : fourCycle ^ 2 ≠ 1 := by
  intro h
  exact (by decide +kernel : (fourCycle ^ 2) 0 ≠ (1 : Equiv.Perm (Fin 5)) 0) (DFunLike.congr_fun h 0)

example : fixedTilingCount (cellR 3) fourCycle = 25 := by
  rw [squareGrid_r_odd 3 fourCycle fourCycle_pow_four (by decide)]
  decide +kernel

example : fixedTilingCount (cellR3 3) fourCycle = 25 := by
  rw [squareGrid_r3_odd 3 fourCycle fourCycle_pow_four (by decide)]
  decide +kernel

-- Transporting along `finTwoEquiv`, which turns the swap of the two cells into negation,
-- counts the tilings of a two-cell board fixed by a swap of the cells and of two tiles.
example : Fintype.card {F : Fin 2 → Fin 3 //
    ∀ a, F (Equiv.swap 0 1 a) = Equiv.swap (0 : Fin 3) 1 (F a)} = 3 := by
  rw [Fintype.card_congr
    (OddQuarterTurn.tilingsCongr finTwoEquiv (Equiv.swap 0 1) not (by decide)
      (Equiv.swap (0 : Fin 3) 1))]
  decide +kernel

end MetaMathlibExt
