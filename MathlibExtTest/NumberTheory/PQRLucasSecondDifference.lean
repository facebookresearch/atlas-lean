/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.PQRLucasSecondEvaluations

/-! Regression tests for the second-kind $(p,q)$-$r$-Lucas difference formula. -/

namespace MetaMathlibExt

-- Independently compute both sides at n = 0, with q = 0 allowed.
example : pqRLucasSecond 1 2 (2 : ℚ) 4 2 0 1 0 = 3 := by
  norm_num [pqRLucasSecond_zero]

example : (2 + 1 : ℚ) * pqRFibonacci 1 (2 / 2) (4 / 2) 2 0 1 1 -
    2 * 2 * pqRFibonacci 1 2 4 2 0 1 0 = 3 := by
  norm_num [pqRFibonacci_one, pqRFibonacci_zero]

-- The first nonzero tail: the two Lucas summands have values 8 and 18.
example : pqRLucasSecond 1 2 (2 : ℚ) 4 2 3 1 2 = 26 := by
  norm_num [pqRLucasSecond_at_order_succ, Nat.choose_succ_succ]

-- On the Fibonacci side, the successive values used here are 4 and 14.
example : (2 + 1 : ℚ) * pqRFibonacci 1 (2 / 2) (4 / 2) 2 3 1 3 -
    2 * 2 * pqRFibonacci 1 2 4 2 3 1 2 = 26 := by
  have step (n : ℕ) (hn : 1 ≤ n) (a b : ℚ) :=
    pqRFibonacci_succ_eq_right (r := 1) (n := n) le_rfl hn a b 2 3 1
  norm_num [step 2 (by decide), step 1 le_rfl, pqRFibonacci_zero, pqRFibonacci_one]

example : pqRLucasSecond 1 2 (2 : ℚ) 4 2 3 1 2 =
    (2 + 1 : ℚ) * pqRFibonacci 1 (2 / 2) (4 / 2) 2 3 1 3 -
      2 * 2 * pqRFibonacci 1 2 4 2 3 1 2 :=
  pqRLucasSecond_eq_succ_mul_sub (r := 1) le_rfl 2 2 4 2 3 (by norm_num) 1 2

end MetaMathlibExt
