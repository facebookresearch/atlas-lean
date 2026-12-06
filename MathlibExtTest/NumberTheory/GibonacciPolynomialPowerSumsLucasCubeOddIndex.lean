/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.GibonacciPolynomialPowerSumsLucasCubeOddIndex

/-!
# Tests for cubic sums with Lucas polynomial denominators

At `x = 2`, compute the first two terms of each series using the public polynomial recurrence.
Check that they equal the corresponding total minus the uncanceled tail, without using the
series theorem. Also check both conclusions through the public API at `x = 2`.
At `x = 1`, check the first term of each even-index polynomial series and both public conclusions.
For the even-index Lucas number series, check both initial terms and the telescoping boundary
values via the neighboring-Fibonacci formula, then exercise the public sums.
The odd-index finite-sum checks adapt the test layout in
`MathlibExtTest.NumberTheory.GibonacciPolynomialPowerSumsCubeOddIndex`.
-/

namespace MathlibExtTest.NumberTheory.GibonacciPolynomialPowerSumsLucasCubeOddIndex

open MetaMathlibExt Polynomial

local notation "F" => fun n : ℕ ↦ aeval (2 : ℝ) (generalizedFibonacciPolynomial 0 1 X 1 n)
local notation "L" => fun n : ℕ ↦ aeval (2 : ℝ) (generalizedFibonacciPolynomial 2 X X 1 n)

-- The shift by one leaves the boundary cubes at indices 2 and 6.
example : (14 * L 9 + 6 * L 3) / (L 3 ^ 2 + 8) ^ 3 +
    (14 * L 15 + 6 * L 5) / (L 5 ^ 2 + 8) ^ 3 = 1 / 216 - 1 / L 6 ^ 3 := by
  norm_num [generalizedFibonacciPolynomial_add_two, map_ofNat]

-- The shift by two leaves two initial cubes and two tail cubes, scaled by 1/8.
example : (70 * F 9 - 6 * F 3) / (L 3 ^ 2 - 32) ^ 3 +
    (70 * F 15 - 6 * F 5) / (L 5 ^ 2 - 32) ^ 3 =
    43 / 2744 - (1 / L 5 ^ 3 + 1 / L 7 ^ 3) / 8 := by
  norm_num [generalizedFibonacciPolynomial_add_two, map_ofNat]

example : ∑' n : ℕ, (14 * L (6 * (n + 1) + 3) + 6 * L (2 * (n + 1) + 1)) /
    (L (2 * (n + 1) + 1) ^ 2 + 8) ^ 3 = 1 / 216 := by
  have h := (tsum_lucasPoly_cube_odd_index (by norm_num : 0 < (2 : ℝ))).1
  norm_num [add_assoc] at h ⊢
  exact h

example : ∑' n : ℕ, (70 * F (6 * (n + 1) + 3) - 6 * F (2 * (n + 1) + 1)) /
    (L (2 * (n + 1) + 1) ^ 2 - 32) ^ 3 = 43 / 2744 := by
  have h := (tsum_lucasPoly_cube_odd_index (by norm_num : 0 < (2 : ℝ))).2
  norm_num at h ⊢
  exact h

local notation "F₁" => fun n : ℕ ↦ aeval (1 : ℝ) (generalizedFibonacciPolynomial 0 1 X 1 n)
local notation "L₁" => fun n : ℕ ↦ aeval (1 : ℝ) (generalizedFibonacciPolynomial 2 X X 1 n)

-- At x = 1, the first shift-one summand uses L₂ = 3 and L₆ = 18.
example : (4 * L₁ 6 - 3 * L₁ 2) / (L₁ 2 ^ 2 - 5) ^ 3 = 63 / 64 := by
  norm_num [generalizedFibonacciPolynomial_add_two, map_ofNat]

-- The shift-two series starts at center 4: L₄ = 7, F₄ = 3 and F₁₂ = 144.
example : (8 * F₁ 12 + 3 * F₁ 4) / (L₁ 4 ^ 2 + 5) ^ 3 = 43 / 5832 := by
  norm_num [generalizedFibonacciPolynomial_add_two, map_ofNat]

example : ∑' n : ℕ, (4 * L₁ (6 * (n + 1)) - 3 * L₁ (2 * (n + 1))) /
    (L₁ (2 * (n + 1)) ^ 2 - 5) ^ 3 = 1 := by
  have h := (tsum_lucasPoly_cube_even_index (by norm_num : 0 < (1 : ℝ))).1
  norm_num at h ⊢
  exact h

example : ∑' n : ℕ, (8 * F₁ (6 * (n + 2)) + 3 * F₁ (2 * (n + 2))) /
    (L₁ (2 * (n + 2)) ^ 2 + 5) ^ 3 = 74 / 9261 := by
  have h := (tsum_lucasPoly_cube_even_index (by norm_num : 0 < (1 : ℝ))).2
  norm_num at h ⊢
  exact h

-- The shift-one series starts at center 2, with L₂ = 3 and L₆ = 18.
example : (4 * (lucasNumber 6 : ℝ) - 3 * (lucasNumber 2 : ℝ)) /
    ((lucasNumber 2 : ℝ) ^ 2 - 5) ^ 3 = 63 / 64 := by
  norm_num [lucasNumber_add_one_eq_fib_add_fib 5, lucasNumber_add_one_eq_fib_add_fib 1,
    Nat.fib_add_two]

-- The shift-two series starts at center 4, with L₄ = 7, F₄ = 3 and F₁₂ = 144.
example : (8 * (Nat.fib 12 : ℝ) + 3 * (Nat.fib 4 : ℝ)) /
    ((lucasNumber 4 : ℝ) ^ 2 + 5) ^ 3 = 43 / 5832 := by
  norm_num [lucasNumber_add_one_eq_fib_add_fib 3, Nat.fib_add_two]

-- The surviving Lucas numbers are L₁ for the first sum and L₂ and L₄ for the second.
example : 1 / (lucasNumber 1 : ℝ) ^ 3 = 1 ∧
    (1 / (lucasNumber 2 : ℝ) ^ 3 + 1 / (lucasNumber 4 : ℝ) ^ 3) / 5 = 74 / 9261 := by
  norm_num [lucasNumber_add_one_eq_fib_add_fib 0, lucasNumber_add_one_eq_fib_add_fib 1,
    lucasNumber_add_one_eq_fib_add_fib 3, Nat.fib_add_two]

example :
    (∑' n : ℕ, (4 * (lucasNumber (6 * (n + 1)) : ℝ) - 3 * (lucasNumber (2 * (n + 1)) : ℝ)) /
        ((lucasNumber (2 * (n + 1)) : ℝ) ^ 2 - 5) ^ 3) = 1 :=
  tsum_lucas_cube_even_index.1

example :
    (∑' n : ℕ, (8 * (Nat.fib (6 * (n + 2)) : ℝ) + 3 * (Nat.fib (2 * (n + 2)) : ℝ)) /
        ((lucasNumber (2 * (n + 2)) : ℝ) ^ 2 + 5) ^ 3) = 74 / 9261 :=
  tsum_lucas_cube_even_index.2

end MathlibExtTest.NumberTheory.GibonacciPolynomialPowerSumsLucasCubeOddIndex
