/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Int.Fib.Basic
import MathlibExt.NumberTheory.Recurrences.SignedFibonacciBinomialIntegral
import Mathlib.Tactic.NormNum

/-! # The sign at even order in the signed Fibonacci integral -/

open MetaMathlibExt

-- At n=k=2 the terms at indices 2, 0, −2 have unsigned sum −8. The printed
-- factor (−1)^(n+1) changes it to +8, not −8.
example : (8 : ℝ) = 2 * ∫ y in (-2 : ℝ)..2, (Real.sqrt 5 * y + 1) := by
  have h := fib_binomial_sum_eq_integral (fun t => (Int.fib t : ℝ)) (by simp)
    (fun j => by simp only [Int.fib_add_two, Int.cast_add, add_comm]) (k := 2) (by norm_num)
    (n := 2) (by decide)
  have h₂ : Int.fib (-2) = -1 := by decide
  norm_num [Finset.sum_range_succ, Nat.choose, h₂] at h
  simpa using h
