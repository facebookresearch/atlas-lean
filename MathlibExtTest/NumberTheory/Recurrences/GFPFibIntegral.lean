/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.GFPFibIntegral
import Mathlib.Tactic.NormNum

/-! # Tests for the generalized Fibonacci polynomial integral -/

open MetaMathlibExt Polynomial

-- With d = X, g = -1 and x = 2, the discriminant is zero and F₃(2) = 3.
example : aeval (2 : ℝ) (generalizedFibonacciPolynomial 0 1 X (-1) 3) = 3 ∧
    3 / 2 ^ 3 * (∫ _ in (-1 : ℝ)..1, (2 : ℝ) ^ 2) = 3 := by
  norm_num [generalizedFibonacciPolynomial]

-- At the lower endpoint n = 2 the odd part of the integrand integrates to zero.
example (x : ℝ) : x = 2 / (2 : ℝ) ^ 2 * (∫ y in (-1 : ℝ)..1, x + y * Real.sqrt (x ^ 2)) := by
  simpa [generalizedFibonacciPolynomial] using
    gfp_fib_eval_eq_integral (X : ℤ[X]) 0 x (by simp [sq_nonneg]) (n := 2) (by decide)

-- Positive discriminant: F₄(1) = 7 for d = 2X - 1 and g = 3.
example : (7 : ℝ) = 4 / 2 ^ 4 *
    (∫ y in (-1 : ℝ)..1, (1 + y * Real.sqrt 13) ^ 3) := by
  have hd : aeval (1 : ℝ) (2 * X - 1 : ℤ[X]) = 1 := by
    simp only [map_sub, map_mul, map_ofNat, aeval_X, map_one]
    norm_num
  have hg : aeval (1 : ℝ) (3 : ℤ[X]) = 3 := map_ofNat _ _
  have h := gfp_fib_eval_eq_integral (2 * X - 1 : ℤ[X]) 3 (1 : ℝ)
    (by rw [hd, hg]; norm_num) (n := 4) (by decide)
  simp only [generalizedFibonacciPolynomial_add_two, generalizedFibonacciPolynomial_zero,
    generalizedFibonacciPolynomial_one, map_add, map_mul, hd, hg, map_zero, map_one] at h
  norm_num at h ⊢
  exact h
