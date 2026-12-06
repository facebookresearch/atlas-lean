/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeCounting.PrimeLogPartialSummation

/-! # Tests for the prime logarithm partial-summation identity -/

open MeasureTheory

example (x : ℝ) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p) =
      Chebyshev.theta x / x + ∫ t in Set.Ioc 1 x, Chebyshev.theta t / t ^ 2 :=
  Chebyshev.sum_log_div_prime_eq_theta_div_add_integral x

-- At a negative endpoint the interval is empty and the boundary term vanishes.
example :
    Chebyshev.theta (-1) / (-1) + (∫ t in Set.Ioc 1 (-1), Chebyshev.theta t / t ^ 2) = 0 := by
  rw [← Chebyshev.sum_log_div_prime_eq_theta_div_add_integral]
  rw [Nat.floor_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)]
  simp

-- Here the interval has positive length and is still below the first prime.
example :
    Chebyshev.theta (3 / 2) / (3 / 2) + (∫ t in Set.Ioc 1 (3 / 2), Chebyshev.theta t / t ^ 2) = 0 := by
  rw [← Chebyshev.sum_log_div_prime_eq_theta_div_add_integral]
  have h : ⌊(3 / 2 : ℝ)⌋₊ = 1 := (Nat.floor_eq_iff' (by decide)).2 (by norm_num)
  simp [h]

-- The endpoint 2 contributes the first prime.
example :
    Chebyshev.theta 2 / 2 + (∫ t in Set.Ioc 1 2, Chebyshev.theta t / t ^ 2) = Real.log 2 / 2 := by
  rw [← Chebyshev.sum_log_div_prime_eq_theta_div_add_integral]
  have h : Nat.primesLE 2 = {2} := by decide
  simp [h]

-- Both primes contribute at the endpoint 3.
example :
    Chebyshev.theta 3 / 3 + (∫ t in Set.Ioc 1 3, Chebyshev.theta t / t ^ 2) =
      Real.log 2 / 2 + Real.log 3 / 3 := by
  rw [← Chebyshev.sum_log_div_prime_eq_theta_div_add_integral]
  have h : Nat.primesLE 3 = {2, 3} := by decide
  simp [h]

example (x : ℝ) : Chebyshev.theta x / x ≤ ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p := by
  rw [Chebyshev.sum_log_div_prime_eq_theta_div_add_integral]
  exact le_add_of_nonneg_right (integral_nonneg fun t ↦ div_nonneg (Chebyshev.theta_nonneg t) (sq_nonneg t))
