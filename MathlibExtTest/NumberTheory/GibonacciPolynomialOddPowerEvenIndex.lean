/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.GibonacciPolynomialOddPowerEvenIndex

/-!
# Tests for the Fibonacci polynomial odd-power series

At `x = 1` and `m = 1`, compute the first two summands from the public recurrence and compare
with the expected total minus the uncanceled tail for shifts `k = 1` and `k = 2`. The client
examples recover the even-index totals from Corollary 4.4 of Lin and Zhou.
At odd indices, both shifts start at center 3; the first summand is computed independently
for each shift before checking the corresponding series totals through the public API.
-/

namespace MathlibExtTest.NumberTheory.GibonacciPolynomialOddPowerEvenIndex

open MetaMathlibExt Polynomial

local notation "F" => fun i : ℕ ↦ aeval (1 : ℝ) (generalizedFibonacciPolynomial 0 1 X 1 i)
local notation "L" => fun i : ℕ ↦ aeval (1 : ℝ) (generalizedFibonacciPolynomial 2 X X 1 i)

-- Centers 2 and 4: the surviving tail is at Fibonacci index 5, where the value is 5.
example : (F 6 * L 3 + 3 * F 2 * L 1) / (F 2 ^ 2 + F 1 ^ 2) ^ 3 +
    (F 12 * L 3 + 3 * F 4 * L 1) / (F 4 ^ 2 + F 1 ^ 2) ^ 3 = 5 - 5 / 5 ^ 3 := by
  norm_num [generalizedFibonacciPolynomial_add_two, map_ofNat]

-- Centers 4 and 6: the tail uses Fibonacci indices 6 and 8, with values 8 and 21.
example : (L 12 * F 6 - 3 * L 4 * F 2) / (F 4 ^ 2 - F 2 ^ 2) ^ 3 +
    (L 18 * F 6 - 3 * L 6 * F 2) / (F 6 ^ 2 - F 2 ^ 2) ^ 3 =
      140 / 27 - 5 / 8 ^ 3 - 5 / 21 ^ 3 := by
  norm_num [generalizedFibonacciPolynomial_add_two, map_ofNat]

example : ∑' n : ℕ, (4 * F (6 * (n + 1)) + 3 * F (2 * (n + 1))) /
    (F (2 * (n + 1)) ^ 2 + 1) ^ 3 = 5 := by
  have ho : Odd (1 : ℕ) := by decide
  have h := (tsum_fibPoly_odd_pow_even_index (k := 1) (by norm_num : 0 < (1 : ℝ))
    (by decide) 1).1 ho
  have hindex (n : ℕ) : 2 * (n + 1) * 3 = 6 * (n + 1) := by omega
  norm_num [ho, Finset.sum_range_succ, generalizedFibonacciPolynomial_add_two, map_ofNat, hindex,
    mul_comm (F _) (4 : ℝ)] at h ⊢
  exact h

example : ∑' n : ℕ, (8 * L (6 * (n + 2)) - 3 * L (2 * (n + 2))) /
    (F (2 * (n + 2)) ^ 2 - 1) ^ 3 = 140 / 27 := by
  have h := (tsum_fibPoly_odd_pow_even_index (k := 2) (by norm_num : 0 < (1 : ℝ))
    (by decide) 1).2 (by decide)
  have he : ¬ Odd (2 : ℕ) := by decide
  have hindex (n : ℕ) : 2 * (n + 2) * 3 = 6 * (n + 2) := by omega
  rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide)] at h
  norm_num [he, Finset.sum_range_succ, generalizedFibonacciPolynomial_add_two, map_ofNat, hindex,
    mul_comm (L _) (8 : ℝ), ← sub_eq_add_neg] at h ⊢
  exact h

-- Odd shift: the numerator is 34 * 4 - 3 * 2 and the denominator is (4 - 1)^3.
example : (F 9 * L 3 - 3 * F 3 * L 1) / (F 3 ^ 2 - F 1 ^ 2) ^ 3 = 130 / 27 := by
  norm_num [generalizedFibonacciPolynomial_add_two, map_ofNat]

-- Even shift: the numerator is 76 * 8 + 3 * 4 and the denominator is (4 + 1)^3.
example : (L 9 * F 6 + 3 * L 3 * F 2) / (F 3 ^ 2 + F 2 ^ 2) ^ 3 = 124 / 25 := by
  norm_num [generalizedFibonacciPolynomial_add_two, map_ofNat]

example : ∑' n : ℕ, (4 * F ((2 * (n + 1) + 1) * 3) - 3 * F (2 * (n + 1) + 1)) /
    (F (2 * (n + 1) + 1) ^ 2 - 1) ^ 3 = 5 := by
  have ho : Odd (1 : ℕ) := by decide
  have h := (tsum_fibPoly_odd_pow_odd_index (k := 1) (by norm_num : 0 < (1 : ℝ))
    (by decide) 1).1 ho
  norm_num [ho, Finset.sum_range_succ, generalizedFibonacciPolynomial_add_two, map_ofNat,
    mul_comm (F _) (4 : ℝ), ← sub_eq_add_neg] at h ⊢
  exact h

example : ∑' n : ℕ, (8 * L ((2 * (n + 1) + 1) * 3) + 3 * L (2 * (n + 1) + 1)) /
    (F (2 * (n + 1) + 1) ^ 2 + 1) ^ 3 = 45 / 8 := by
  have h := (tsum_fibPoly_odd_pow_odd_index (k := 2) (by norm_num : 0 < (1 : ℝ))
    (by decide) 1).2 (by decide)
  have he : ¬ Odd (2 : ℕ) := by decide
  rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide)] at h
  norm_num [he, Finset.sum_range_succ, generalizedFibonacciPolynomial_add_two, map_ofNat,
    mul_comm (L _) (8 : ℝ)] at h ⊢
  exact h

end MathlibExtTest.NumberTheory.GibonacciPolynomialOddPowerEvenIndex
