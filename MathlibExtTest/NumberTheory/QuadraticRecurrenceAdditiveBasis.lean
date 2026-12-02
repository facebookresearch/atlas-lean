/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Analysis.Normed.Group.AddCircle
import MathlibExt.NumberTheory.QuadraticRecurrenceAdditiveBasis

namespace MathlibExtTest.NumberTheory.QuadraticRecurrenceAdditiveBasis

open MathlibExt.NumberTheory.QuadraticRecurrenceAdditiveBasisErdosProblem1147Wanted

-- The next odd denominator after the seed gives a concrete Pell solution.
example : Odd (99 : ℤ) ∧ Odd (35 : ℤ) ∧ (99 : ℤ) ^ 2 - 8 * 35 ^ 2 = 1 := by
  norm_num [Int.odd_iff]

-- In the split 35 = 18 + 17, the quadratic phase difference is 35√2. Its nearest
-- integer is 49, and the distance is too large for both summands to have error < 3/16.
example : (3 : ℝ) / 8 < ‖(↑(√2 * 18 ^ 2 - √2 * 17 ^ 2 : ℝ) : UnitAddCircle)‖ := by
  have hlo : (395 : ℝ) / 280 < √2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hhi : √2 < (99 : ℝ) / 70 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have hr : round (35 * √2 : ℝ) = 49 := by
    rw [round_eq_iff]
    constructor <;> norm_num <;> linarith
  rw [show (√2 * 18 ^ 2 - √2 * 17 ^ 2 : ℝ) = 35 * √2 by ring, UnitAddCircle.norm_eq, hr]
  norm_num
  exact lt_of_lt_of_le (by linarith : (3 : ℝ) / 8 < 35 * √2 - 49) (le_abs_self _)

-- For the fixed small summand 2, the complementary limiting phase has representative
-- 1/2 + 63√2/16. Its distance from 6, the nearest integer, exceeds 1/100.
example : (1 : ℝ) / 100 < ‖(↑(1 / 2 + (63 / 16) * √2 : ℝ) : UnitAddCircle)‖ := by
  have hlo : (7 : ℝ) / 5 < √2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hhi : √2 < (3 : ℝ) / 2 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have hr : round (1 / 2 + (63 / 16) * √2 : ℝ) = 6 := by
    rw [round_eq_iff]
    constructor <;> norm_num <;> linarith
  rw [UnitAddCircle.norm_eq, hr]
  norm_num
  exact lt_of_lt_of_le (by linarith : (1 : ℝ) / 100 < 1 / 2 + (63 / 16) * √2 - 6)
    (le_abs_self _)

-- The public refutation is usable without unfolding the proposition.
example (h : quadraticRecurrenceSetIsBasisOfOrderTwo) : False :=
  quadraticRecurrenceSetIsBasisOfOrderTwo_refuted h

end MathlibExtTest.NumberTheory.QuadraticRecurrenceAdditiveBasis
