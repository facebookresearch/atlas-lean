/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.PQRLucasPolynomialEvaluations

/-! # Tests for the first-kind $(p,q)$-Lucas difference formula -/

open MetaMathlibExt

-- At n = 0, the Lucas value is s + 1 and the subtracted Fibonacci term is zero.
example : pqRLucas 2 3 (2 : ℚ) 3 2 3 1 0 = 4 ∧
    (3 + 1 : ℚ) * pqRFibonacci 2 (2 / 2) (3 / 3) 2 3 1 1 -
      3 * 2 * pqRFibonacci 2 2 3 2 3 1 0 = 4 := by
  simp only [pqRLucas_zero, pqRFibonacci_zero, pqRFibonacci_one]
  norm_num

-- At n = r + 1 the second Lucas summand enters, but U_n still has only its k = 0 term.
-- For r = s = 1, x = p = 2 and y = q = 3, the Lucas sum is 8 + 6.
-- The two Fibonacci values on the right, before applying the multipliers, are 11 and 4.
example : pqRLucas 1 1 (2 : ℚ) 3 2 3 1 2 = 14 ∧
    (1 + 1 : ℚ) * pqRFibonacci 1 (2 / 2) (3 / 3) 2 3 1 3 -
      1 * 2 * pqRFibonacci 1 2 3 2 3 1 2 = 14 := by
  have h2 (a b : ℚ) : pqRFibonacci 1 a b 2 3 1 2 = 2 * a := by
    rw [pqRFibonacci_succ_eq_left (r := 1) (n := 1) (by decide) (by decide)]
    simp [pqRFibonacci_zero, pqRFibonacci_one]
  constructor
  · rw [pqRLucas_order_add_one]
    norm_num [show (1 + 1 : ℕ).choose 2 = 1 by decide]
  · rw [pqRFibonacci_succ_eq_left (r := 1) (n := 2) (by decide) (by decide), h2, h2,
      show 2 - 1 = 1 from rfl, pqRFibonacci_one]
    norm_num

-- A client can use the difference formula without unfolding either polynomial.
example : pqRLucas 1 1 (2 : ℚ) 3 2 3 1 2 =
    (1 + 1 : ℚ) * pqRFibonacci 1 (2 / 2) (3 / 3) 2 3 1 3 -
      1 * 2 * pqRFibonacci 1 2 3 2 3 1 2 :=
  pqRLucas_eq_succ_mul_sub (r := 1) (by decide) 1 2 3 2 3 (by norm_num) (by norm_num) 1 2

-- At n = 4 the three Lucas terms are 64, 46 and 18 for m = 1; for m = 0 only
-- the k = 2 term changes, from 2 * 3^2 to 2 * 3.
example : pqRLucas 1 1 (1 : ℚ) 1 2 3 1 4 = 128 ∧
    pqRLucas 1 1 (1 : ℚ) 1 2 3 0 4 = 116 := by
  norm_num [pqRLucas_one_four]

-- Independently, the Fibonacci recurrence gives U₅(1/2, 1/3) = 111 or 105,
-- respectively, and U₄(1, 1) = 94 in both cases.
example : 2 * pqRFibonacci 1 (1 / 2 : ℚ) (1 / 3) 2 3 1 5 -
    pqRFibonacci 1 1 1 2 3 1 4 = 128 ∧
    2 * pqRFibonacci 1 (1 / 2 : ℚ) (1 / 3) 2 3 0 5 -
      pqRFibonacci 1 1 1 2 3 0 4 = 116 := by
  have step (n : ℕ) (hn : 1 ≤ n) (a b : ℚ) (m : ℕ) :=
    pqRFibonacci_succ_eq_left (r := 1) (n := n) (by decide) hn a b 2 3 m
  norm_num [step 4 (by decide), step 3 (by decide), step 2 (by decide), step 1 (by decide),
    pqRFibonacci_zero, pqRFibonacci_one]

example : pqRLucas 1 1 (1 : ℚ) 1 2 3 1 4 =
    (1 + 1 : ℚ) * pqRFibonacci 1 (1 / 2) (1 / 3) 2 3 1 5 -
      1 * 1 * pqRFibonacci 1 1 1 2 3 1 4 :=
  pqRLucas_eq_succ_mul_sub (r := 1) (by decide) 1 1 1 2 3 (by norm_num) (by norm_num) 1 4
