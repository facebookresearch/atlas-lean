/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.GibonacciPolynomialPowerSumsTsumLucasPolyOddPowEvenIndex

/-!
# Tests for the Lucas polynomial odd-power series at even indices

At `x = 1` and `m = 1`, compute the first two summands from the public recurrence and compare
with the expected total minus the uncanceled tail for shifts `k = 1` and `k = 2`. The client
examples use the public theorem to recover the two totals from Corollary 4.6 of Lin and Zhou.
-/

namespace MathlibExtTest.NumberTheory.GibonacciPolynomialPowerSumsTsumLucasPolyOddPowEvenIndex

open MetaMathlibExt Polynomial

local notation "F" => fun i : ℕ ↦ aeval (1 : ℝ) (generalizedFibonacciPolynomial 0 1 X 1 i)
local notation "L" => fun i : ℕ ↦ aeval (1 : ℝ) (generalizedFibonacciPolynomial 2 X X 1 i)

-- Centers 2 and 4: the surviving tail is at Lucas index 5, where the value is 11.
example : (L 6 * L 3 - 3 * L 2 * L 1) / (L 2 ^ 2 - 5 * F 1 ^ 2) ^ 3 +
    (L 12 * L 3 - 3 * L 4 * L 1) / (L 4 ^ 2 - 5 * F 1 ^ 2) ^ 3 = 1 - 1 / 11 ^ 3 := by
  norm_num [generalizedFibonacciPolynomial_add_two, map_ofNat]

-- Centers 4 and 6: the tail uses Lucas indices 6 and 8, with values 18 and 47.
example : (F 12 * F 6 + 3 * F 4 * F 2) / (L 4 ^ 2 + 5 * F 2 ^ 2) ^ 3 +
    (F 18 * F 6 + 3 * F 6 * F 2) / (L 6 ^ 2 + 5 * F 2 ^ 2) ^ 3 =
      74 / 9261 - 1 / 5 / 18 ^ 3 - 1 / 5 / 47 ^ 3 := by
  norm_num [generalizedFibonacciPolynomial_add_two, map_ofNat]

example : ∑' n : ℕ, (4 * L (6 * (n + 1)) - 3 * L (2 * (n + 1))) /
    (L (2 * (n + 1)) ^ 2 - 5) ^ 3 = 1 := by
  have ho : Odd (1 : ℕ) := by decide
  have h := (tsum_lucasPoly_odd_pow_even_index (k := 1) (by norm_num : 0 < (1 : ℝ))
    (by decide) 1).1 ho
  have hindex (n : ℕ) : 2 * (n + 1) * 3 = 6 * (n + 1) := by omega
  norm_num [ho, Finset.sum_range_succ, generalizedFibonacciPolynomial_add_two, map_ofNat, hindex,
    mul_comm (L _) (4 : ℝ), ← sub_eq_add_neg] at h ⊢
  exact h

example : ∑' n : ℕ, (8 * F (6 * (n + 2)) + 3 * F (2 * (n + 2))) /
    (L (2 * (n + 2)) ^ 2 + 5) ^ 3 = 74 / 9261 := by
  have h := (tsum_lucasPoly_odd_pow_even_index (k := 2) (by norm_num : 0 < (1 : ℝ))
    (by decide) 1).2 (by decide)
  have he : ¬ Odd (2 : ℕ) := by decide
  have hindex (n : ℕ) : 2 * (n + 2) * 3 = 6 * (n + 2) := by omega
  rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide)] at h
  norm_num [he, Finset.sum_range_succ, generalizedFibonacciPolynomial_add_two, map_ofNat, hindex,
    mul_comm (F _) (8 : ℝ)] at h ⊢
  exact h

end MathlibExtTest.NumberTheory.GibonacciPolynomialPowerSumsTsumLucasPolyOddPowEvenIndex
