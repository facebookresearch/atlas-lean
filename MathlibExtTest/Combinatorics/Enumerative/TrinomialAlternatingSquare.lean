/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.TrinomialAlternatingSquare
import MathlibExt.Combinatorics.Enumerative.TrinomialEvenGenerating
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MetaMathlibExt Polynomial

example (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n + 1), (trinomialCoefficient n k : ℤ) ^ 2 * (-1) ^ k =
      (trinomialCoefficient n n : ℤ) := sum_trinomialCoefficient_sq_alternating n

-- Compute the first rows directly from the defining polynomial, not from the identity.
example : ∑ k ∈ Finset.range 1, (trinomialCoefficient 0 k : ℤ) ^ 2 * (-1) ^ k = 1 := by
  simp [trinomialCoefficient]

example : ∑ k ∈ Finset.range 3, (trinomialCoefficient 1 k : ℤ) ^ 2 * (-1) ^ k = 1 := by
  norm_num [Finset.sum_range_succ, trinomialCoefficient, coeff_add, coeff_X, coeff_X_pow, coeff_one]

-- The coefficients of the square are 1, 2, 3, 2, 1 in ascending degree.
private theorem row_two (k : ℕ) : trinomialCoefficient 2 k =
    (1 + X * 2 + X ^ 2 * 3 + X ^ 3 * 2 + X ^ 4 : ℕ[X]).coeff k := by
  exact congrArg (fun p : ℕ[X] => p.coeff k) (by ring)

-- Flipping all signs to positive gives 19; omitting the last signed term gives 2.
example :
    (∑ k ∈ Finset.range 5, (trinomialCoefficient 2 k : ℤ) ^ 2 * (-1) ^ k) = 3 ∧
    (∑ k ∈ Finset.range 5, (trinomialCoefficient 2 k : ℤ) ^ 2) = 19 ∧
    (∑ k ∈ Finset.range 4, (trinomialCoefficient 2 k : ℤ) ^ 2 * (-1) ^ k) = 2 := by
  norm_num [Finset.sum_range_succ, row_two, coeff_add, coeff_X, coeff_X_pow, coeff_one]

-- Evaluate the even generating polynomial at zero to read its constant coefficient.
private theorem rowConstant (n : ℕ) : trinomialCoefficient n 0 = 1 := by
  have h := sum_trinomialCoefficient_even n 0 0 (by norm_num)
  rw [Finset.sum_eq_single 0] at h
  · norm_num at h
    exact_mod_cast h
  · intro i _ hi
    simp [zero_pow hi]
  · simp

private theorem rowTwoMiddle : trinomialCoefficient 2 2 = 3 := by
  have h := trinomialCoefficient_absorption 2 2 (by decide)
  norm_num [trinomialCoefficient_one_one, rowConstant] at h
  exact_mod_cast h

private theorem rowTwoLast : trinomialCoefficient 2 4 = 1 := by
  have h := sum_trinomialCoefficient_even 2 1 1 (by norm_num)
  norm_num [Finset.sum_range_succ, rowConstant, rowTwoMiddle] at h
  have h' : (trinomialCoefficient 2 4 : ℂ) = 1 := by linear_combination h
  exact_mod_cast h'

-- Independent checks use the coefficient APIs, not the new identities.
private theorem evenSquaresTwo :
    ∑ k ∈ Finset.range 3, (trinomialCoefficient 2 (2 * k) : ℚ) ^ 2 = 11 := by
  norm_num [Finset.sum_range_succ, rowConstant, rowTwoMiddle, rowTwoLast]

private theorem diagonalOne :
    ∑ k ∈ Finset.range (1 / 2 + 1),
      (trinomialCoefficient 1 (1 - 2 * k) : ℚ) * trinomialCoefficient 1 (2 * k) = 1 := by
  norm_num [Finset.sum_range_succ, rowConstant, trinomialCoefficient_one_one]

private theorem diagonalTwo :
    ∑ k ∈ Finset.range (2 / 2 + 1),
      (trinomialCoefficient 2 (2 - 2 * k) : ℚ) * trinomialCoefficient 2 (2 * k) = 6 := by
  norm_num [Finset.sum_range_succ, rowConstant, rowTwoMiddle]

-- Clients check the value of each formula, including the odd-index correction.
example : (trinomialCoefficient 4 4 : ℚ) / 2 + (trinomialCoefficient 2 2 : ℚ) / 2 = 11 :=
  (sum_trinomialCoefficient_even_sq 2).1.symm.trans evenSquaresTwo

example : (trinomialCoefficient 2 1 : ℚ) / 2 = 1 := by
  have h := (sum_trinomialCoefficient_even_sq 1).2.symm.trans diagonalOne
  have odd : ¬ Even (1 : ℕ) := by decide
  simpa only [ite_eq_right odd, zero_div, add_zero] using h

example : (trinomialCoefficient 4 2 : ℚ) / 2 + (trinomialCoefficient 2 1 : ℚ) / 2 = 6 := by
  have h := (sum_trinomialCoefficient_even_sq 2).2.symm.trans diagonalTwo
  have even : Even (2 : ℕ) := by decide
  simpa only [ite_eq_left even] using h
