/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.RestrictedSignedSumsetFibonacciGrowth
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open MetaMathlibExt

-- The direct computations do not invoke the bound under test.
example : (restrictedSignedSumset 3 (orderedFinset (![1, 3, 5, 9] : Fin 4 → ℤ))).card = 18 := by
  decide +kernel

example : (restrictedSignedSumset 3 (orderedFinset (![1, 2, 3, 5] : Fin 4 → ℤ))).card = 19 := by
  decide +kernel

example : (restrictedSignedSumset 4 (orderedFinset (![1, 2, 3, 5, 8] : Fin 5 → ℤ))).card = 35 := by
  decide +kernel

example : (restrictedSignedSumset 4 (orderedFinset (![2, 3, 7, 11, 19] : Fin 5 → ℤ))).card = 50 := by
  decide +kernel

-- With the last recurrence at equality, the excluded paper witness is the translated minimum.
example : (8 + (-10 : ℤ)) ∈ (restrictedSignedSumset 3 {1, 2, 3, 5}).image (8 + ·) ∧
    ((restrictedSignedSumset 3 {1, 2, 3, 5}).image (8 + ·)).filter (· < -2) = ∅ ∧
    -2 + 3 + 5 - (8 : ℤ) = -2 ∧ (-2 : ℤ) ∈ restrictedSignedSumset 4 {1, 2, 3, 5, 8} := by
  decide +kernel

-- The exact theorem is callable at h = 3 and across an induction step at equality.
example : (17 : ℤ) ≤ (restrictedSignedSumset 3 (orderedFinset (![1, 2, 3, 5] : Fin 4 → ℤ))).card := by
  apply card_restrictedSignedSumset_ge_of_fibonacci_growth 3 (by decide)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at hij <;> decide
  · decide
  · decide

example : (26 : ℤ) ≤
    (restrictedSignedSumset 4 (orderedFinset (![1, 2, 3, 5, 8] : Fin 5 → ℤ))).card := by
  apply card_restrictedSignedSumset_ge_of_fibonacci_growth 4 (by decide)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at hij <;> decide
  · decide
  · decide

example : (26 : ℤ) ≤
    (restrictedSignedSumset 4 (orderedFinset (![2, 3, 7, 11, 19] : Fin 5 → ℤ))).card := by
  apply card_restrictedSignedSumset_ge_of_fibonacci_growth 4 (by decide)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at hij <;> decide
  · decide
  · decide

-- Dropping growth fails already at h = 3; strengthening it to strict growth drops valid inputs.
example : ¬ ((17 : ℤ) ≤ (restrictedSignedSumset 3 {1, 3, 5, 7}).card) := by
  decide +kernel

example : ¬ ((5 : ℤ) > 2 + 3) ∧ ¬ ((8 : ℤ) > 3 + 5) ∧
    (11 : ℤ) > 3 + 7 ∧ (19 : ℤ) > 7 + 11 := by
  decide
