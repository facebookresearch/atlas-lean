/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.TorusSecondReflectionOdd

open MetaMathlibExt

private def swapDesigns : Equiv.Perm Bool := Equiv.swap false true

private theorem swapDesigns_sq : swapDesigns ^ 2 = 1 := by
  rw [swapDesigns, sq, Equiv.swap_mul_self]

-- On the 2 × 3 torus, shift a = 0 leaves fixed cells, so the design swap rules out
-- fixed tilings. Shift a = 1 pairs the six cells and allows eight tilings for each b.
example : ∀ a : ZMod 2, ∀ b : ZMod 3,
    fixedTilingCount (fun c => cellR2F 2 3 (c.1 + a, c.2 + b)) swapDesigns =
      (if a = 0 then 0 else 8) := by
  unfold fixedTilingCount
  decide

example : torusShiftSum 2 3 (cellR2F 2 3) swapDesigns = 24 := by
  rw [rectangularTorus_r2f_odd 2 3 swapDesigns swapDesigns_sq ⟨1, rfl⟩]
  unfold tileFixedCount
  decide

-- Height one leaves only the horizontal translation: eight tilings for the zero
-- shift and two constant tilings for each of the two nonzero shifts.
example : torusShiftSum 3 1 (cellR2F 3 1) (1 : Equiv.Perm Bool) = 12 := by
  rw [rectangularTorus_r2f_odd 3 1 (1 : Equiv.Perm Bool) (by simp) ⟨0, rfl⟩]
  unfold tileFixedCount
  decide

private def swapTwoOfThree : Equiv.Perm (Fin 3) := Equiv.swap 0 1

private theorem swapTwoOfThree_sq : swapTwoOfThree ^ 2 = 1 := by
  rw [swapTwoOfThree, sq, Equiv.swap_mul_self]

-- The only cell is fixed, so only the unswapped design contributes.
example : torusShiftSum 1 1 (cellR2F 1 1) swapTwoOfThree = 1 := by
  rw [squareTorus_r2f_odd 1 swapTwoOfThree swapTwoOfThree_sq ⟨0, rfl⟩]
  unfold tileFixedCount
  decide

-- At each vertical shift there are 27 tilings for a = 0 and three for each
-- nonzero a: odd cycles must use the unswapped design, even cycles may use any.
example : torusShiftSum 3 3 (cellR2F 3 3) swapTwoOfThree = 99 := by
  rw [squareTorus_r2f_odd 3 swapTwoOfThree swapTwoOfThree_sq ⟨1, rfl⟩]
  unfold tileFixedCount
  decide
