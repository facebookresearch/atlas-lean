/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SquareGridSecondReflectionOdd

/-! # Tests for the second reflection of an odd square grid -/

open MetaMathlibExt

-- The unique cell is fixed, and a swap of both designs leaves no choice for that cell.
example : fixedTilingCount (cellR2F 1 1) (Equiv.swap (0 : Fin 2) 1) = 0 := by
  rw [squareGrid_r2f_odd 1 _ (by simp [sq]) (by decide)]
  decide

-- Direct enumeration checks the one-cell count without invoking the formula.
example : fixedTilingCount (cellR2F 1 1) (Equiv.swap (0 : Fin 2) 1) = 0 := by decide

-- There are three fixed cells and three pairs; the swap fixes just one of three designs.
example : fixedTilingCount (cellR2F 3 3) (Equiv.swap (0 : Fin 3) 1) = 27 := by
  rw [squareGrid_r2f_odd 3 _ (by simp [sq]) (by decide)]
  decide

-- With the identity design action, all choices on the three fixed cells are available.
example : fixedTilingCount (cellR2F 3 3) (1 : Equiv.Perm (Fin 2)) = 64 := by
  rw [squareGrid_r2f_odd 3 _ (one_pow 2) (by decide)]
  decide
