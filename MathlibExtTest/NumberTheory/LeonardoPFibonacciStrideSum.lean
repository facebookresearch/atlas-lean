/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LeonardoPFibonacciStrideSum

/-! # Tests for the Fibonacci stride-sum identity -/

open MathlibExt.NumberTheory.LeonardoPWanted MetaMathlibExt

-- At stride one and residue zero the initial Fibonacci term contributes zero.
example : seqAZ 1 5 = 12 := by
  rw [show (5 : ℤ) = ((5 * 1 + 0 : ℕ) : ℤ) by decide,
    seqAZ_eq_sum_fibonacciP 1 0 5 (by decide) (by decide)]
  simp only [fibonacciP_one]
  decide

-- With a nonzero residue, only the four odd-indexed Fibonacci 2-numbers occur.
example : seqAZ 2 7 = 11 := by
  rw [show (7 : ℤ) = ((3 * 2 + 1 : ℕ) : ℤ) by decide,
    seqAZ_eq_sum_fibonacciP 2 1 3 (by decide) (by decide)]
  norm_num [Finset.sum_range_succ]
  simp (disch := decide) only [fibonacciP_rec, Nat.reduceSub, fibonacciP_eq_one, fibonacciP_zero]
  decide
