/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.RFibonacciPolynomialBinet

/-!
# Tests for the r-Fibonacci Binet formula
-/

open MetaMathlibExt Polynomial

-- With `r = 2`, the values at indices 0 through 4 are 0, 1, 7, 49, 307.
example : rFibonacciPolynomial 2 (7 : ℚ) (-36) 4 = 307 := by
  have h₁ := rFibonacciPolynomial_succ_of_lt (7 : ℚ) (-36) (by decide : 0 < 2)
  have h₂ := rFibonacciPolynomial_succ_of_lt (7 : ℚ) (-36) (by decide : 1 < 2)
  have h₃ := rFibonacciPolynomial_succ_of_le (7 : ℚ) (-36) (by decide : 2 ≤ 2)
  have h₄ := rFibonacciPolynomial_succ_of_le (7 : ℚ) (-36) (by decide : 2 ≤ 3)
  norm_num [h₁, h₂, h₃, h₄, rFibonacciPolynomial_zero]

-- The roots 3, 6, -2 have sum 7, pairwise products summing to 0, and product -36.
example : (∑ k : Fin 3, (![3, 6, -2] : Fin 3 → ℚ) k ^ 4 /
    (3 * (![3, 6, -2] : Fin 3 → ℚ) k - 2 * 7)) = 307 := by
  norm_num [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]

-- At `r = 1` in characteristic two, the roots of `X^2 - X` are 0 and 1.
private def binaryRoots : Fin 2 → ZMod 2 := ![0, 1]

example : rFibonacciPolynomial 1 (1 : ZMod 2) 0 3 = 1 := by
  have h₁ := rFibonacciPolynomial_succ_of_lt (1 : ZMod 2) 0 (by decide : 0 < 1)
  have h₂ := rFibonacciPolynomial_succ_of_le (1 : ZMod 2) 0 (by decide : 1 ≤ 1)
  have h₃ := rFibonacciPolynomial_succ_of_le (1 : ZMod 2) 0 (by decide : 1 ≤ 2)
  simp [h₁, h₂, h₃]

example : (∑ k, binaryRoots k ^ 3 / (2 * binaryRoots k - 1)) = 1 := by
  have h₀ : binaryRoots 0 = 0 := rfl
  have h₁ : binaryRoots 1 = 1 := rfl
  rw [Fin.sum_univ_two, h₀, h₁]
  simp [show (2 : ZMod 2) = 0 by decide, show -(1 : ZMod 2) = 1 by decide]

example : rFibonacciPolynomial 1 (1 : ZMod 2) 0 3 =
    ∑ k, binaryRoots k ^ 3 / (2 * binaryRoots k - 1) := by
  have hα : Function.Injective binaryRoots := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have hP : (X ^ (1 + 1) - C (1 : ZMod 2) * X ^ 1 - C 0 : (ZMod 2)[X]) =
      ∏ k, (X - C (binaryRoots k)) := by
    simp [Fin.prod_univ_two, binaryRoots, pow_two, mul_sub]
  simpa [one_add_one_eq_two] using
    rFibonacciPolynomial_eq_sum_roots (by decide : 1 ≤ 1) 1 0 binaryRoots hα hP 2
