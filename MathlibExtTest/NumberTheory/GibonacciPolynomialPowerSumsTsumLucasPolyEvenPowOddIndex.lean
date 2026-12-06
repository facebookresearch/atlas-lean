/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.GibonacciPolynomialPowerSumsTsumLucasPolyEvenPowOddIndex

/-!
# Tests for the odd-index Lucas polynomial even-power series

At `x = 1`, evaluate the first two fourth-power summands without using the series theorem.
Compare with the initial reciprocal Lucas block minus the two terms left at the upper end of
the finite telescope (a single term after cancellation for shift 1). The client examples then
instantiate the infinite sum for each parity.
-/

namespace MathlibExtTest.NumberTheory.GibonacciPolynomialPowerSumsTsumLucasPolyEvenPowOddIndex

open MetaMathlibExt Polynomial

local notation "F" => fun i : ℕ ↦ aeval (1 : ℝ) (generalizedFibonacciPolynomial 0 1 X 1 i)
local notation "L" => fun i : ℕ ↦ aeval (1 : ℝ) (generalizedFibonacciPolynomial 2 X X 1 i)

-- Odd shift: the signs square to one, and the reciprocal indices are even.
example :
    ∑ n ∈ Finset.range 2, (∑ j ∈ Finset.range 2, ((4 : ℕ).choose j : ℝ) *
      F (2 * (2 - j)) * F ((4 * n + 6) * (2 - j))) / (L (2 * n + 3) ^ 2 + 5) ^ 4 =
      1 / 5 * (1 / (3 : ℝ) ^ 4 - 1 / (18 : ℝ) ^ 4) := by
  norm_num [Finset.sum_range_succ, generalizedFibonacciPolynomial_add_two, map_ofNat]

-- Even shift: the sign alternates with `j`, and the reciprocal indices are odd.
example :
    ∑ n ∈ Finset.range 2, (∑ j ∈ Finset.range 2, ((4 : ℕ).choose j : ℝ) * (-1) ^ j *
      F (4 * (2 - j)) * F ((4 * n + 6) * (2 - j))) / (L (2 * n + 3) ^ 2 - 5) ^ 4 =
      1 / 5 * (1 / (1 : ℝ) ^ 4 + 1 / (4 : ℝ) ^ 4 - 1 / (11 : ℝ) ^ 4 - 1 / (29 : ℝ) ^ 4) := by
  norm_num [Finset.sum_range_succ, generalizedFibonacciPolynomial_add_two, map_ofNat]

example : ∑' n : ℕ, F (4 * (n + 1) + 2) / (L (2 * (n + 1) + 1) ^ 2 + 5) ^ 2 = 1 / 45 := by
  have h := tsum_lucasPoly_even_pow_odd_index (k := 1) (m := 1)
    (by norm_num : 0 < (1 : ℝ)) (by decide) (by decide)
  have ho : Odd (1 : ℕ) := by decide
  norm_num [ho, Finset.sum_range_succ, generalizedFibonacciPolynomial_add_two, map_ofNat] at h ⊢
  exact h

example : ∑' n : ℕ, 3 * F (4 * (n + 1) + 2) / (L (2 * (n + 1) + 1) ^ 2 - 5) ^ 2 = 17 / 80 := by
  have h := tsum_lucasPoly_even_pow_odd_index (k := 2) (m := 1)
    (by norm_num : 0 < (1 : ℝ)) (by decide) (by decide)
  have he : ¬ Odd (2 : ℕ) := by decide
  rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide)] at h
  norm_num [he, Finset.sum_range_succ, generalizedFibonacciPolynomial_add_two, map_ofNat] at h ⊢
  exact h

end MathlibExtTest.NumberTheory.GibonacciPolynomialPowerSumsTsumLucasPolyEvenPowOddIndex
