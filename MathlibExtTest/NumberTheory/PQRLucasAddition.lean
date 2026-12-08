/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PQRLucasPolynomialEvaluations
import Mathlib.Tactic.NormNum

/-! # Tests for the first-kind $(p,q)$-Lucas splitting formula -/

namespace MathlibExtTest.NumberTheory.PQRLucasAddition

open MetaMathlibExt

-- With p = 2 and q = 3, the shifted Fibonacci term is U₃(1,1) = 2·4 + 3 = 11.
private theorem scaled_fib_three : pqRFibonacci 1 (2 / 2 : ℚ) (3 / 3) 2 3 1 3 = 11 := by
  rw [pqRFibonacci_succ_eq_left (n := 2) (by decide) (by decide)]
  norm_num [pqRFibonacci_one]
  rw [pqRFibonacci_succ_eq_left (n := 1) (by decide) (by decide)]
  norm_num [pqRFibonacci_zero, pqRFibonacci_one]

-- Independently evaluate V₂ and the splitting expression at type s = 1.
example : pqRLucas 1 1 (2 : ℚ) 3 2 3 1 2 = 14 ∧
    pqRFibonacci 1 (2 / 2 : ℚ) (3 / 3) 2 3 1 3 +
      1 * 3 * pqRFibonacci 1 (2 : ℚ) (3 * 3 ^ 1) 2 3 1 1 = 14 := by
  constructor
  · rw [pqRLucas_order_add_one]
    norm_num
  · rw [scaled_fib_three]
    norm_num [pqRFibonacci_one]

-- Type zero is outside the source's range: both sides are 11 in the same instance.
example : pqRLucas 1 0 (2 : ℚ) 3 2 3 1 2 = 11 ∧
    pqRFibonacci 1 (2 / 2 : ℚ) (3 / 3) 2 3 1 3 +
      0 * 3 * pqRFibonacci 1 (2 : ℚ) (3 * 3 ^ 1) 2 3 1 1 = 11 := by
  constructor
  · rw [pqRLucas_order_add_one]
    norm_num
  · rw [scaled_fib_three]
    norm_num

example : pqRLucas 1 1 (2 : ℚ) 3 2 3 1 2 =
    pqRFibonacci 1 (2 / 2 : ℚ) (3 / 3) 2 3 1 3 +
      1 * 3 * pqRFibonacci 1 (2 : ℚ) (3 * 3 ^ 1) 2 3 1 1 :=
  pqRLucas_eq_pqRFibonacci_add (r := 1) (n := 2) (by decide) (by decide) 1 (2 : ℚ) 3 2 3
    (by norm_num) (by norm_num) 1

-- At n = 4 the short term is U₃(2,9) = 59, not U₃(2,3) = 41. With the common
-- U₅(1,1) = 1561, the unshifted expression would give 1684 instead of 1738.
example : pqRLucas 1 1 (2 : ℚ) 3 2 3 1 4 = 1738 ∧
    pqRFibonacci 1 (2 / 2 : ℚ) (3 / 3) 2 3 1 5 +
      1 * 3 * pqRFibonacci 1 (2 : ℚ) (3 * 3 ^ 1) 2 3 1 3 = 1738 ∧
    pqRFibonacci 1 (2 / 2 : ℚ) (3 / 3) 2 3 1 5 +
      1 * 3 * pqRFibonacci 1 (2 : ℚ) 3 2 3 1 3 = 1684 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pqRLucas_one_four]
    norm_num
  all_goals
    norm_num [pqRFibonacci_succ_eq_left (r := 1) (n := 4) (by decide) (by decide),
      pqRFibonacci_succ_eq_left (r := 1) (n := 3) (by decide) (by decide),
      pqRFibonacci_succ_eq_left (r := 1) (n := 2) (by decide) (by decide),
      pqRFibonacci_succ_eq_left (r := 1) (n := 1) (by decide) (by decide),
      pqRFibonacci_zero, pqRFibonacci_one]

end MathlibExtTest.NumberTheory.PQRLucasAddition
