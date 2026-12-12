/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.CylinderSecondReflectionOdd

/-! # Tests for the second reflection of an odd-height cylinder -/

open MetaMathlibExt

private def swapTwo : Equiv.Perm (Fin 2) := Equiv.swap 0 1

private def swapThree : Equiv.Perm (Fin 3) := Equiv.swap 0 1

-- At height one only the middle row remains. The shift of order three must use the fixed
-- design, not either of the two swapped designs.
example : addOrderOf (1 : ZMod 3) = 3 := ZMod.addOrderOf_one 3

example : fixedTilingCount (fun c => cellR2F 3 1 (c.1 + 1, c.2)) swapThree = 1 := by
  decide +kernel

example : cylinderShiftSum 3 1 (cellR2F 3 1) swapThree = 3 := by
  rw [cylinder_r2f_odd 3 1 swapThree (by decide +kernel) (by decide)]
  decide +kernel

-- An even-order shift permits alternating designs on the middle row; the zero shift does not.
example : addOrderOf (1 : ZMod 2) = 2 := ZMod.addOrderOf_one 2

example : fixedTilingCount (fun c => cellR2F 2 1 (c.1 + 1, c.2)) swapTwo = 2 := by
  decide +kernel

example : fixedTilingCount (cellR2F 2 1) swapTwo = 0 := by decide +kernel

-- At height three there is one middle row and one pair. The order-two shift has one middle-row
-- cycle and two paired-row cycles, and the zero shift still contributes nothing.
example : fixedTilingCount (fun c => cellR2F 2 3 (c.1 + 1, c.2)) swapTwo = 8 := by
  decide +kernel

example : cylinderShiftSum 2 3 (cellR2F 2 3) swapTwo = 8 := by
  rw [cylinder_r2f_odd 2 3 swapTwo (by decide +kernel) (by decide)]
  decide +kernel

-- In width one, the only shift has order one. The middle row rejects a swap with no fixed tile.
example : cylinderShiftSum 1 3 (cellR2F 1 3) swapTwo = 0 := by
  rw [cylinder_r2f_odd 1 3 swapTwo (by decide +kernel) (by decide)]
  decide +kernel
