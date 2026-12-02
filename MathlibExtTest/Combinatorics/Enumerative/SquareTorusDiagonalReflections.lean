/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SquareTorusDiagonalReflections

/-! # Regression tests for diagonal reflections on square tori -/

open MetaMathlibExt

private def swapThree : Equiv.Perm (Fin 3) := Equiv.swap 0 1

private theorem swapThree_sq : swapThree ^ 2 = 1 := by
  rw [swapThree, sq, Equiv.swap_mul_self]

private def swapTwo : Equiv.Perm (Fin 2) := Equiv.swap 0 1

private theorem swapTwo_sq : swapTwo ^ 2 = 1 := by
  rw [swapTwo, sq, Equiv.swap_mul_self]

-- On the one-cell torus, a design swap without fixed designs contributes zero.
example : torusShiftSum 1 1 (cellRF 1) swapTwo = 0 := by
  rw [squareTorus_rf 1 swapTwo swapTwo_sq]
  decide +kernel

-- The sole shift of the antidiagonal also fixes the sole cell.
example : torusShiftSum 1 1 (cellR3F 1) swapThree = 1 := by
  rw [squareTorus_r3f 1 swapThree swapThree_sq]
  decide +kernel

-- Directly enumerate the shifts with d = 1 and d = 2 on the 2 × 2 torus.
example : fixedTilingCount (fun c => cellRF 2 (c.1 + 1, c.2 + 1)) swapThree = 3 := by
  decide +kernel

example : fixedTilingCount (fun c => cellRF 2 (c.1 + 1, c.2)) swapThree = 3 := by
  decide +kernel

example : fixedTilingCount (fun c => cellR3F 2 (c.1, c.2 + 1)) swapTwo = 2 := by
  decide +kernel

-- Only the d = 2 shifts contribute when the design action has no fixed points.
example : torusShiftSum 2 2 (cellRF 2) swapTwo = 4 := by
  rw [squareTorus_rf 2 swapTwo swapTwo_sq]
  decide +kernel

example : torusShiftSum 2 2 (cellR3F 2) swapTwo = 4 := by
  rw [squareTorus_r3f 2 swapTwo swapTwo_sq]
  decide +kernel

-- On the 3 × 3 torus the zero-sum shifts contribute 27 each; the six order-three
-- shifts have one 3-cycle and one 6-cycle, so each contributes three.
example : torusShiftSum 3 3 (cellRF 3) swapThree = 99 := by
  rw [squareTorus_rf 3 swapThree swapThree_sq]
  decide +kernel

example : torusShiftSum 3 3 (cellR3F 3) swapThree = 99 := by
  rw [squareTorus_r3f 3 swapThree swapThree_sq]
  decide +kernel

-- Modulo three the antidiagonal has order-three translation at (2, 1), but not at (1, 1).
-- Using a + b instead of a - b would interchange these cases.
example : fixedTilingCount (fun c => cellR3F 3 (c.1 + 2, c.2 + 1))
    (1 : Equiv.Perm (Fin 2)) = 4 := by
  decide +kernel

example : fixedTilingCount (fun c => cellR3F 3 (c.1 + 1, c.2 + 1))
    (1 : Equiv.Perm (Fin 2)) = 64 := by
  decide +kernel
