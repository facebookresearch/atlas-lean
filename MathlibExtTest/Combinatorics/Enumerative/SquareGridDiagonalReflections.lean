/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SquareGridDiagonalReflections

/-! # Regression tests for diagonal-reflection tiling counts -/

namespace MetaMathlibExt

-- For two designs and the identity action, a diagonal has two fixed cells and one pair.
example : fixedTilingCount (cellRF 2) (1 : Equiv.Perm (Fin 2)) = 8 := by decide +kernel

-- A swap on three designs leaves one fixed design for both anti-diagonal cells.
example : fixedTilingCount (cellR3F 2) (Equiv.swap (0 : Fin 3) 1) = 3 := by decide +kernel

-- The sole cell is fixed even on the anti-diagonal of the one-cell board.
example : fixedTilingCount (cellR3F 1) (Equiv.swap (0 : Fin 2) 1) = 0 := by decide +kernel

end MetaMathlibExt
