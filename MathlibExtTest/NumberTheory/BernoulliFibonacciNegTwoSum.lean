/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.BernoulliFibonacciExpansion
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for the Bernoulli–Fibonacci sum with weights `(-2)^n` -/

open MathlibExt.NumberTheory.FiniteSumsFibLucasWanted

-- At `m = 1`, the three summands are `1`, `-1`, and `√5`.
example :
    ∑ n ∈ Finset.range 2, ∑ k ∈ Finset.range (n + 1),
        (-2 : ℝ) ^ n * (Real.sqrt 5) ^ k * (Nat.choose n k : ℝ) *
          (Nat.choose 1 n : ℝ) * (bernoulli k : ℝ) *
          ((Nat.fib (n - k + 1) : ℝ) / (n - k + 1 : ℕ)) =
      Real.sqrt 5 := by
  norm_num [Finset.sum_range_succ, bernoulli_one]
  ring

-- The right-hand side independently evaluates to the same value.
example : (Real.sqrt 5) ^ 1 = Real.sqrt 5 := pow_one _

-- A client obtains the degree-two identity from the public theorem.
example :
    ∑ n ∈ Finset.range 3, ∑ k ∈ Finset.range (n + 1),
        (-2 : ℝ) ^ n * (Real.sqrt 5) ^ k * (Nat.choose n k : ℝ) *
          (Nat.choose 2 n : ℝ) * (bernoulli k : ℝ) *
          ((Nat.fib (n - k + 1) : ℝ) / (n - k + 1 : ℕ)) =
      (Real.sqrt 5) ^ 2 :=
  sum_neg_two_pow_bernoulli_fib 2
