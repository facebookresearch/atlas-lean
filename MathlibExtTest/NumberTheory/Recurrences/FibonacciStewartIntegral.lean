/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.Recurrences.FibonacciStewartIntegral

-- Check the public statement, including the positive-index hypothesis and the natural exponent.
example {n : ℕ} (hn : 1 ≤ n) :
    (Nat.fib n : ℝ) = n / 2 ^ n * ∫ y in (-1 : ℝ)..1, (1 + y * Real.sqrt 5) ^ (n - 1) :=
  MetaMathlibExt.fib_eq_integral_one_add_mul_sqrt_five hn

-- At n = 1 the integrand is identically one.
example : (1 : ℝ) / 2 ^ (1 : ℕ) *
    (∫ y in (-1 : ℝ)..1, (1 + y * Real.sqrt 5) ^ (1 - 1 : ℕ)) = 1 := by
  norm_num [intervalIntegral.integral_const]

-- At n = 2 the linear term integrates to zero on the symmetric interval.
example : (2 : ℝ) / 2 ^ (2 : ℕ) *
    (∫ y in (-1 : ℝ)..1, (1 + y * Real.sqrt 5) ^ (2 - 1 : ℕ)) = 1 := by
  have hlinear : IntervalIntegrable (fun y : ℝ => y * Real.sqrt 5) MeasureTheory.volume (-1) 1 :=
    (continuous_id.mul continuous_const).intervalIntegrable ..
  rw [show (2 - 1 : ℕ) = 1 by decide]
  simp only [pow_one]
  rw [intervalIntegral.integral_add intervalIntegrable_const hlinear,
    intervalIntegral.integral_mul_const, integral_id]
  norm_num [intervalIntegral.integral_const]
