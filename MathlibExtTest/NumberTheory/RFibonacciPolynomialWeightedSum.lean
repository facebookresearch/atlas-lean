/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RFibonacciPolynomialWeightedSum
import Mathlib.Tactic.NormNum

/-! # Tests for geometrically weighted r-Fibonacci sums -/

open MetaMathlibExt

private theorem fibonacci_values :
    rFibonacciPolynomial 1 (1 : ℚ) 1 1 = 1 ∧ rFibonacciPolynomial 1 (1 : ℚ) 1 2 = 1 ∧
    rFibonacciPolynomial 1 (1 : ℚ) 1 3 = 2 ∧ rFibonacciPolynomial 1 (1 : ℚ) 1 4 = 3 := by
  have h1 := rFibonacciPolynomial_succ_of_lt (r := 1) (n := 0) (1 : ℚ) 1 (by decide)
  have hs (k : ℕ) (h : 1 ≤ k) := rFibonacciPolynomial_succ_of_le (n := k) (1 : ℚ) 1 h
  have h2 := hs 1 le_rfl
  have h3 := hs 2 (by decide)
  have h4 := hs 3 (by decide)
  norm_num [rFibonacciPolynomial_zero] at h1 h2 h3 h4
  norm_num [h1, h2, h3, h4]

-- The sum is 1 + 2 + 4·2, and the closed form gives (1 - 8·3 - 4·4·2) / (-5).
example :
    (∑ j ∈ Finset.Icc 1 3, (2 : ℚ) ^ (j - 1) * rFibonacciPolynomial 1 1 1 j) = 11 ∧
    (1 - (2 : ℚ) ^ 3 * rFibonacciPolynomial 1 1 1 (3 + 1)
        - 2 ^ (1 + 1) * 1 * ∑ j ∈ Finset.Icc 1 1,
            2 ^ (3 + j - 1 - 1) * rFibonacciPolynomial 1 1 1 (3 + j - 1))
        / (1 - 2 * 1 - 2 ^ (1 + 1) * 1) = 11 := by
  obtain ⟨h1, h2, h3, h4⟩ := fibonacci_values
  have hi : Finset.Icc (1 : ℕ) 3 = {1, 2, 3} := by decide
  constructor <;> norm_num [hi, h1, h2, h3, h4]

-- When n = 0 < r, the left interval is empty and both indices in the right window are zero.
example :
    (∑ j ∈ Finset.Icc 1 0, (2 : ℚ) ^ (j - 1) * rFibonacciPolynomial 2 1 1 j) = 0 ∧
    (1 - (2 : ℚ) ^ 0 * rFibonacciPolynomial 2 1 1 (0 + 1)
        - 2 ^ (2 + 1) * 1 * ∑ j ∈ Finset.Icc 1 2,
            2 ^ (0 + j - 2 - 1) * rFibonacciPolynomial 2 1 1 (0 + j - 2))
        / (1 - 2 * 1 - 2 ^ (2 + 1) * 1) = 0 := by
  have hi : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  have h1 := rFibonacciPolynomial_succ_of_lt (r := 2) (n := 0) (1 : ℚ) 1 (by decide)
  constructor <;> norm_num [hi, h1, rFibonacciPolynomial_zero]

-- The public theorem also applies when the weight parameter is zero.
example :
    ∑ j ∈ Finset.Icc 1 3, (0 : ℚ) ^ (j - 1) * rFibonacciPolynomial 1 1 1 j = 1 := by
  rw [sum_pow_mul_rFibonacciPolynomial le_rfl 1 1 0 (by norm_num)]
  norm_num
