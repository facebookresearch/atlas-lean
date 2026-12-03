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

private noncomputable def geometricSum (j : ℤ) : ℝ := (2 : ℝ) ^ j + (3 : ℝ) ^ j

-- With roots 2 and 3, the two ratios at k = -1 are 1/3 and 1/2, respectively.
example :
    (geometricSum ((-1 : ℤ) + 1) - 2 * geometricSum (-1)) /
        (geometricSum 1 - 2 * geometricSum 0) = (3 : ℝ) ^ (-1 : ℤ) ∧
      (geometricSum ((-1 : ℤ) + 1) - 3 * geometricSum (-1)) /
        (geometricSum 1 - 3 * geometricSum 0) = (2 : ℝ) ^ (-1 : ℤ) := by
  constructor <;> norm_num [geometricSum, zpow_neg]

example :
    (geometricSum ((-1 : ℤ) + 1) - 2 * geometricSum (-1)) /
        (geometricSum 1 - 2 * geometricSum 0) = (3 : ℝ) ^ (-1 : ℤ) ∧
      (geometricSum ((-1 : ℤ) + 1) - 3 * geometricSum (-1)) /
        (geometricSum 1 - 3 * geometricSum 0) = (2 : ℝ) ^ (-1 : ℤ) := by
  have hW (j : ℤ) : geometricSum (j + 2) = 5 * geometricSum (j + 1) - 6 * geometricSum j := by
    simp only [geometricSum, zpow_add₀ (show (2 : ℝ) ≠ 0 by norm_num),
      zpow_add₀ (show (3 : ℝ) ≠ 0 by norm_num), zpow_one, zpow_two]
    ring
  obtain ⟨h₂, h₃⟩ := horadam_sub_root_mul_div_eq_zpow geometricSum 5 6 2 3
    (by norm_num) hW (by norm_num) (by norm_num) (-1)
  exact ⟨h₂ (by norm_num [geometricSum]), h₃ (by norm_num [geometricSum])⟩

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
