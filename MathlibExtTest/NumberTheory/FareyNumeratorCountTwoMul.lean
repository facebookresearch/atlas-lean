/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FareyNumeratorCountTwoMul

open MathlibExt.NumberTheory.FareyNumeratorWanted

-- For n = 7 the denominators are 3, 5, 7 with numerator 2, and 5, 7 with numerator 4.
example : (fareyNumeratorCount 7 4 : ℤ) = fareyNumeratorCount 7 2 - Nat.totient 2 := by
  have h2 : fareyNumeratorCount 7 2 = 3 := by
    apply Nat.cast_injective (R := ℚ)
    exact (fareyNumeratorCount_formula 2 7 (by decide) (by decide)).trans (by decide +kernel)
  have h4 : fareyNumeratorCount 7 4 = 2 := by
    apply Nat.cast_injective (R := ℚ)
    exact (fareyNumeratorCount_formula 4 7 (by decide) (by decide)).trans (by decide +kernel)
  rw [h2, h4]
  decide +kernel

-- For n = 10 the denominators are 4, 5, 7, 8, 10 with numerator 3, and 7 with numerator 6.
-- The parity sum is -1: only the divisor 3 contributes.
example : 2 * (fareyNumeratorCount 10 6 : ℤ) = fareyNumeratorCount 10 3 - Nat.totient 3 +
    ∑ d ∈ Nat.divisors 3, ArithmeticFunction.moebius d * (((10 / d) % 2 : ℕ) : ℤ) := by
  have h3 : fareyNumeratorCount 10 3 = 5 := by
    apply Nat.cast_injective (R := ℚ)
    exact (fareyNumeratorCount_formula 3 10 (by decide) (by decide)).trans (by decide +kernel)
  have h6 : fareyNumeratorCount 10 6 = 1 := by
    apply Nat.cast_injective (R := ℚ)
    exact (fareyNumeratorCount_formula 6 10 (by decide) (by decide)).trans (by decide +kernel)
  rw [h3, h6]
  decide +kernel

-- At the smallest admissible order for numerator 1, 1/1 counts, and 2/3 is the only doubled case.
example : 2 * (fareyNumeratorCount 3 2 : ℤ) = fareyNumeratorCount 3 1 - Nat.totient 1 - 1 + 1 := by
  have h1 : fareyNumeratorCount 3 1 = 3 := by
    apply Nat.cast_injective (R := ℚ)
    exact (fareyNumeratorCount_formula 1 3 (by decide) (by decide)).trans (by decide +kernel)
  have h2 : fareyNumeratorCount 3 2 = 1 := by
    apply Nat.cast_injective (R := ℚ)
    exact (fareyNumeratorCount_formula 2 3 (by decide) (by decide)).trans (by decide +kernel)
  rw [h1, h2]
  decide +kernel

example : 2 * (fareyNumeratorCount 10 6 : ℤ) = fareyNumeratorCount 10 3 - 3 := by
  have h := (fareyNumeratorCount_two_mul 3 10 (by decide) (by decide)).2 (by decide)
  rw [show 2 * (3 : ℕ) = 6 by decide] at h
  have hcorrection : (Nat.totient 3 : ℤ) + (if (3 : ℕ) = 1 then 1 else 0) -
      (∑ d ∈ Nat.divisors 3, ArithmeticFunction.moebius d * (((10 / d) % 2 : ℕ) : ℤ)) = 3 := by
    decide +kernel
  omega
