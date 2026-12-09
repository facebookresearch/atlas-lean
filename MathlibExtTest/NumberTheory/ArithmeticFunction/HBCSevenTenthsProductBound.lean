/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.ArithmeticFunction.HBCSevenTenthsProductBound

/-! # Tests for the seven-tenths product bound -/

open Finset MetaMathlibExt

namespace HBCSevenTenthsProductBoundTest

private def sharp (i : ℕ) : ℕ := ([0, 4, 16, 225] : List ℕ).getD i 0

-- Stone's length-three example attains the bound and has a strict proper prefix.
example : ∏ i ∈ Icc 1 3, (sharp i : ℝ) = 14400 ∧
    (2 / 7 : ℝ) * (Real.sqrt 15 ^ (2 ^ 3 : ℕ) - Real.sqrt 15 ^ (2 ^ 2 : ℕ)) = 14400 := by
  have hs (j : ℕ) : Real.sqrt 15 ^ (2 * j) = (15 : ℝ) ^ j := by
    rw [pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)]
  rw [show Icc 1 3 = {1, 2, 3} by decide, prod_insert (by decide),
    prod_insert (by decide), prod_singleton,
    show (2 : ℕ) ^ 3 = 2 * 4 by decide, show (2 : ℕ) ^ 2 = 2 * 2 by decide, hs 4, hs 2]
  norm_num [sharp]

example : 14400 ≤ (2 / 7 : ℝ) * (Real.sqrt 15 ^ (2 ^ 3 : ℕ) - Real.sqrt 15 ^ (2 ^ 2 : ℕ)) := by
  have h := hbcAdmissible_seven_tenths_prod_le 3 (by decide) sharp (by decide)
    (by
      intro i hi hik
      obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
      all_goals decide)
    (by
      rw [show Icc 1 3 = {1, 2, 3} by decide, prod_insert (by decide),
        prod_insert (by decide), prod_singleton]
      norm_num [sharp])
    (by
      rw [show Icc 1 (3 - 1) = {1, 2} by decide, prod_insert (by decide), prod_singleton]
      norm_num [sharp])
  rw [show Icc 1 3 = {1, 2, 3} by decide, prod_insert (by decide), prod_insert (by decide),
    prod_singleton] at h
  norm_num [sharp] at h ⊢ <;> assumption

end HBCSevenTenthsProductBoundTest
