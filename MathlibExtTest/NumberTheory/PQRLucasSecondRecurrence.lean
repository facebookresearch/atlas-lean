/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PQRLucasSecondDifference
import Mathlib.Tactic.NormNum

/-! # Tests for the second-kind $(p,q)$-Lucas recurrence-type formula -/

namespace MathlibExtTest.NumberTheory.PQRLucasSecondRecurrence

open MetaMathlibExt

-- At p = 2, q = 3, m = 0, the shifted arguments on the right are (2, 2).
-- The Fibonacci recurrence gives U₅(1, 3/2) = 7075/4, U₄(2, 3) = 692, and U₃(2, 2) = 38.
example : pqRLucasSecond 1 1 (2 : ℚ) 3 2 3 0 4 = 4307 / 2 ∧
    2 * pqRFibonacci 1 (2 : ℚ) 3 2 3 0 4 +
      (1 + 1) * (3 / 2 : ℚ) ^ (4 - 1 : ℕ) * 3 *
        pqRFibonacci 1 (2 : ℚ) (3 * 2 ^ 1 * 3 ^ 0 / 3 ^ 1) 2 3 0 (4 - 1) = 4307 / 2 := by
  constructor
  · rw [pqRLucasSecond_eq_succ_mul_sub (r := 1) (by decide) 1 (2 : ℚ) 3 2 3 (by norm_num) 0 4]
    norm_num [pqRFibonacci_succ_eq_left (r := 1) (n := 4) (by decide) (by decide),
      pqRFibonacci_succ_eq_left (r := 1) (n := 3) (by decide) (by decide),
      pqRFibonacci_succ_eq_left (r := 1) (n := 2) (by decide) (by decide),
      pqRFibonacci_succ_eq_left (r := 1) (n := 1) (by decide) (by decide),
      pqRFibonacci_zero, pqRFibonacci_one]
  · norm_num [pqRFibonacci_succ_eq_left (r := 1) (n := 3) (by decide) (by decide),
      pqRFibonacci_succ_eq_left (r := 1) (n := 2) (by decide) (by decide),
      pqRFibonacci_succ_eq_left (r := 1) (n := 1) (by decide) (by decide),
      pqRFibonacci_zero, pqRFibonacci_one]

-- At the boundary n = r, the U₀ term vanishes. Use type zero as well.
example : pqRLucasSecond 1 0 (2 : ℚ) 3 2 3 0 1 = 2 ∧
    2 * pqRFibonacci 1 (2 : ℚ) 3 2 3 0 1 +
      (1 + 0) * (3 / 2 : ℚ) ^ (1 - 1 : ℕ) * 3 *
        pqRFibonacci 1 (2 : ℚ) (3 * 2 ^ 1 * 3 ^ 0 / 3 ^ 1) 2 3 0 (1 - 1) = 2 := by
  constructor
  · rw [pqRLucasSecond_eq_succ_mul_sub (r := 1) (by decide) 0 (2 : ℚ) 3 2 3 (by norm_num) 0 1]
    norm_num [pqRFibonacci_succ_eq_left (r := 1) (n := 1) (by decide) (by decide),
      pqRFibonacci_zero, pqRFibonacci_one]
  · norm_num [pqRFibonacci_zero, pqRFibonacci_one]

example : pqRLucasSecond 1 1 (2 : ℚ) 3 2 3 0 4 =
    2 * pqRFibonacci 1 (2 : ℚ) 3 2 3 0 4 +
      (1 + 1) * (3 / 2 : ℚ) ^ (4 - 1 : ℕ) * 3 *
        pqRFibonacci 1 (2 : ℚ) (3 * 2 ^ 1 * 3 ^ 0 / 3 ^ 1) 2 3 0 (4 - 1) :=
  pqRLucasSecond_eq_mul_add (r := 1) (n := 4) (by decide) (by decide) 1 (2 : ℚ) 3 2 3
    (by norm_num) (by norm_num) 0

end MathlibExtTest.NumberTheory.PQRLucasSecondRecurrence
