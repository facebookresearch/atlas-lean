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

private noncomputable def rootPower (j : ℤ) : ℝ := (2 : ℝ) ^ j
private noncomputable def companion (j : ℤ) : ℝ := 1 + rootPower j

-- With P = 3, Q = 2, k = -1 and r = 2, the two sides are 5 - 3 and 4 - 2.
example :
    companion 2 * rootPower ((-1 : ℤ) + 1) - 2 * companion (2 - 1) * rootPower (-1) =
      rootPower (-1 + 2 + 1) - 2 * rootPower (-1 + 2 - 1) := by
  norm_num [companion, rootPower, zpow_neg]

example :
    companion 2 * rootPower ((-1 : ℤ) + 1) - 2 * companion (2 - 1) * rootPower (-1) =
      rootPower (-1 + 2 + 1) - 2 * rootPower (-1 + 2 - 1) := by
  have hW (j : ℤ) : rootPower (j + 2) = 3 * rootPower (j + 1) - 2 * rootPower j := by
    simp only [rootPower, zpow_add₀ (show (2 : ℝ) ≠ 0 by norm_num), zpow_one, zpow_two]
    ring
  have hV (j : ℤ) : companion (j + 2) = 3 * companion (j + 1) - 2 * companion j := by
    simp only [companion, hW j]
    ring
  exact horadam_companion_lucas_mul_identity companion rootPower 3 2 (by norm_num)
    hV (by norm_num [companion, rootPower]) (by norm_num [companion, rootPower]) hW (-1) 2

end MathlibExtTest.NumberTheory.Recurrences.HoradamProductExchange
