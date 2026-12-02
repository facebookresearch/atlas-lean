/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.HoradamProductExchange
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathlibExtTest.NumberTheory.Recurrences.HoradamProductExchange

open MetaMathlibExt

private def first (j : ℤ) : ℝ := (j : ℝ) + 2
private def second (j : ℤ) : ℝ := 2 * (j : ℝ) - 1

-- The characteristic polynomial has a repeated root, Q is positive, and k is negative.
example : second 3 * first (-1) - second 2 * first (-2) =
    first 1 * second 1 - first 0 * second 0 := by
  have hFirst (j : ℤ) : first (j + 2) = 2 * first (j + 1) - first j := by
    simp only [first, Int.cast_add, Int.cast_ofNat]
    ring
  have hSecond (j : ℤ) : second (j + 2) = 2 * second (j + 1) - second j := by
    simp only [second, Int.cast_add, Int.cast_ofNat]
    ring
  simpa only [one_mul, show (-2 : ℤ) + 1 = -1 by decide, show (3 : ℤ) - 1 = 2 by decide,
    show (-2 : ℤ) + 3 = 1 by decide, show (1 : ℤ) - 1 = 0 by decide] using
    horadam_product_exchange_identity first second 2 1 one_ne_zero
      (by simpa only [one_mul] using hFirst) (by simpa only [one_mul] using hSecond) 3 (-2)

end MathlibExtTest.NumberTheory.Recurrences.HoradamProductExchange
