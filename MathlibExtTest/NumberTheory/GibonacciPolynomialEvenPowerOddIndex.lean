/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.GibonacciPolynomialEvenPowerOddIndex

/-!
# Tests for the odd-index Fibonacci polynomial even-power series

At `x = 1`, evaluate the first two fourth-power summands without using the series theorem.
Compare with the initial reciprocal block minus the two terms left at the upper end of the
finite telescope (a single term after cancellation for shift 1). The client examples then
instantiate the infinite sum for each parity.
-/

namespace MathlibExtTest.NumberTheory.GibonacciPolynomialEvenPowerOddIndex

open MetaMathlibExt Polynomial

local notation "F" => fun i : ℕ ↦ aeval (1 : ℝ) (generalizedFibonacciPolynomial 0 1 X 1 i)

-- Odd shift: the sign alternates with `j`, and the reciprocal indices are even.
example :
    ∑ n ∈ Finset.range 2, (∑ j ∈ Finset.range 2, ((4 : ℕ).choose j : ℝ) * (-1) ^ j *
      F (2 * (2 - j)) * F ((4 * n + 6) * (2 - j))) / (F (2 * n + 3) ^ 2 - 1) ^ 4 =
      5 * (1 / (1 : ℝ) ^ 4 - 1 / (8 : ℝ) ^ 4) := by
  norm_num [Finset.sum_range_succ, generalizedFibonacciPolynomial_add_two]

-- Even shift: both numerator terms add, and the reciprocal indices are odd.
example :
    ∑ n ∈ Finset.range 2, (∑ j ∈ Finset.range 2, ((4 : ℕ).choose j : ℝ) *
      F (4 * (2 - j)) * F ((4 * n + 6) * (2 - j))) / (F (2 * n + 3) ^ 2 + 1) ^ 4 =
      5 * (1 / (1 : ℝ) ^ 4 + 1 / (2 : ℝ) ^ 4 - 1 / (5 : ℝ) ^ 4 - 1 / (13 : ℝ) ^ 4) := by
  norm_num [Finset.sum_range_succ, generalizedFibonacciPolynomial_add_two]

example : ∑' n : ℕ, F (4 * (n + 1) + 2) / (F (2 * (n + 1) + 1) ^ 2 - 1) ^ 2 = 1 := by
  have h := tsum_fibPoly_even_pow_odd_index (k := 1) (m := 1)
    (by norm_num : 0 < (1 : ℝ)) (by decide) (by decide)
  have ho : Odd (1 : ℕ) := by decide
  simpa [ho, Finset.sum_range_succ, sub_eq_add_neg] using h

example : ∑' n : ℕ, 3 * F (4 * (n + 1) + 2) / (F (2 * (n + 1) + 1) ^ 2 + 1) ^ 2 = 5 / 4 := by
  have h := tsum_fibPoly_even_pow_odd_index (k := 2) (m := 1)
    (by norm_num : 0 < (1 : ℝ)) (by decide) (by decide)
  have he : ¬ Odd (2 : ℕ) := by decide
  rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide)] at h
  norm_num [he, Finset.sum_range_succ, generalizedFibonacciPolynomial_add_two] at h ⊢
  exact h

end MathlibExtTest.NumberTheory.GibonacciPolynomialEvenPowerOddIndex
