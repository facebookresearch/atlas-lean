/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.TrinomialAlternatingSquare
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
