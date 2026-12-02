/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SquareTorusHalfTurnEven

/-! # Tests for half-turn fixed tilings of even square tori -/

open MetaMathlibExt

-- On the 2 × 2 torus, three shifts give four tilings each. The fourth fixes all cells,
-- so with the identity on two tile designs it contributes another sixteen tilings.
example : 4 * torusShiftSum 2 2 (cellR2 2 2) (1 : Equiv.Perm (Fin 2)) = 4 * 28 := by
  rw [squareTorus_r2_even 2 _ (by simp) (by decide)]
  decide +kernel

-- Swapping the only two designs forbids any tiling of the four fixed cells.
example : 4 * torusShiftSum 2 2 (cellR2 2 2) (Equiv.swap (0 : Fin 2) 1) = 4 * 12 := by
  rw [squareTorus_r2_even 2 _ (by simp [sq]) (by decide)]
  decide +kernel

-- Swapping two of three designs leaves one fixed design. With zero two-cell orbits
-- in the all-fixed shift, the exponent-zero term contributes exactly one tiling.
example : 4 * torusShiftSum 2 2 (cellR2 2 2) (Equiv.swap (0 : Fin 3) 1) = 4 * 28 := by
  rw [squareTorus_r2_even 2 _ (by simp [sq]) (by decide)]
  decide +kernel
