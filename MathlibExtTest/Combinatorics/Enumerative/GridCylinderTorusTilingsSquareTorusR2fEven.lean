/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.GridCylinderTorusTilingsSquareTorusR2fEven

/-! # Tests for fixed tilings of the even square torus under `r^2 f` -/

open MetaMathlibExt

private def swapDesigns : Equiv.Perm (Fin 3) := Equiv.swap 0 1

private theorem swapDesigns_sq : swapDesigns ^ 2 = 1 := by
  rw [swapDesigns, sq, Equiv.swap_mul_self]

-- The swap exchanges 0 and 1 but leaves 2 fixed, including under even powers.
example : tileFixedCount swapDesigns 1 = 1 := by decide
example : tileFixedCount swapDesigns 2 = 3 := by decide

-- At the smallest even side length, the horizontal shift of order 1 contributes
-- 9 tilings at the even vertical shift and 1 at the odd one; the horizontal shift
-- of order 2 contributes 9 at each vertical shift. The closed form gives 2 * S = 56.
example : torusShiftSum 2 2 (cellR2F 2 2) swapDesigns = 28 := by
  have h : 2 * torusShiftSum 2 2 (cellR2F 2 2) swapDesigns = 56 := by
    rw [squareTorus_r2f_even 2 _ swapDesigns_sq (by decide)]
    decide +kernel
  omega

-- Direct enumeration over the four shifts agrees with the closed form.
example : torusShiftSum 2 2 (cellR2F 2 2) swapDesigns = 28 := by
  rw [torusShiftSum]
  decide +kernel

-- With no design fixed by the swap, an odd vertical shift (two fixed rows, no pairs
-- at n = 2) contributes only at the horizontal shift of order 2, through t_2 = 2;
-- the closed form gives 2 * S = 24.
example : torusShiftSum 2 2 (cellR2F 2 2) (Equiv.swap (0 : Fin 2) 1) = 12 := by
  have h : 2 * torusShiftSum 2 2 (cellR2F 2 2) (Equiv.swap (0 : Fin 2) 1) = 24 := by
    rw [squareTorus_r2f_even 2 _ (by simp [sq]) (by decide)]
    decide +kernel
  omega

-- At side length 4 with no fixed design, the divisor sum has three terms
-- (1 * 256 + 1 * 512 + 2 * 32); the closed form gives 2 * S = 3328.
example : torusShiftSum 4 4 (cellR2F 4 4) (Equiv.swap (0 : Fin 2) 1) = 1664 := by
  have h : 2 * torusShiftSum 4 4 (cellR2F 4 4) (Equiv.swap (0 : Fin 2) 1) = 3328 := by
    rw [squareTorus_r2f_even 4 _ (by simp [sq]) (by decide)]
    decide +kernel
  omega
