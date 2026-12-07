/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.BalazardBordelles.Tools
import MathlibExt.NumberTheory.ArithmeticFunction.BalazardBordelles.SmallRange
import MathlibExt.NumberTheory.ArithmeticFunction.BalazardBordelles.Reduction
import Mathlib.Tactic.NormNum

/-!
# Tests for `BalazardBordelles` explicit Möbius bounds
-/

open MetaMathlibExt.BalazardBordelles
open scoped ArithmeticFunction.Moebius

example :
    1 * |moebiusDivSum 1| ≤
      |mertensSum 1| + (1 / 1) * (∫ t in Set.Ioc (1 : ℝ) 1, |mertensSum t|) + 8 / 3 :=
  abs_moebiusDivSum_le_of_mertensSum le_rfl

example :
    10 * |moebiusDivSum 10| ≤
      |mertensSum 10| + (1 / 10) * (∫ t in Set.Ioc (1 : ℝ) 10, |mertensSum t|) + 8 / 3 :=
  abs_moebiusDivSum_le_of_mertensSum (by norm_num)

example :
    ∫ t in Set.Ioc (2 : ℝ) 4, t / (Real.log t) ^ (1 : ℝ) ≤
      (((1 : ℝ)⁻¹ / 2) * (1 / (2 * Real.exp 1 * Real.log 2) ^ ((1 : ℝ) / ((1 : ℝ) + 1)) +
        (1 : ℝ) ^ (1 / ((1 : ℝ) + 1))) ^ ((1 : ℝ) + 1)) * 4 ^ 2 / (Real.log 4) ^ (1 : ℝ) :=
  integral_div_log_rpow_le (by norm_num) (by norm_num) (by norm_num)

example : |mertensSum 40| ≤ 0.3 * 40 :=
  abs_mertensSum_le_three_tenths le_rfl

example : |∑ n ∈ Finset.Icc 1 10, (μ n : ℝ) / n| ≤ 1 :=
  abs_sum_moebius_div_le_one 10

example : |∑ n ∈ Finset.Icc 1 ⌊(33 : ℝ)⌋₊, (μ n : ℝ) / n| < (0.19 : ℝ) / Real.log 33 :=
  moebius_div_bound_part_a_small le_rfl (by norm_num)

example : |∑ n ∈ Finset.Icc 1 ⌊(6000 : ℝ)⌋₊, (μ n : ℝ) / n| < (0.19 : ℝ) / Real.log 6000 :=
  moebius_div_bound_part_a_small (by norm_num) le_rfl

example : |∑ n ∈ Finset.Icc 1 ⌊(2 : ℝ)⌋₊, (μ n : ℝ) / n| < 546 / (Real.log 2) ^ 2 :=
  moebius_div_bound_part_b_small (by norm_num) (by norm_num)

example : ∫ t in Set.Ioc (1 : ℝ) 685, |mertensSum t| = 2232 :=
  integral_Ioc_abs_mertensSum_685

example
    (hM1 : ∀ t : ℝ, 685 ≤ t → |mertensSum t| ≤ 0.10917 * t / Real.log t)
    (hM2 : ∀ t : ℝ, 1 < t → |mertensSum t| ≤ 362.7 * t / (Real.log t) ^ 2) :
    (∀ x : ℝ, 33 ≤ x →
      |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) / n| < (0.19 : ℝ) / Real.log x) ∧
    (∀ x : ℝ, 1 < x →
      |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) / n| < 546 / (Real.log x) ^ 2) :=
  summatory_moebius_div_bound_of_el_marraki hM1 hM2

-- Concrete regression at `x = 5 / 2` (`⌊5/2⌋₊ = 2`, `μ(1) = 1`, `μ(2) = -1`):
-- `M(5/2) = 1 - 1 = 0` and `m(5/2) = 1 - 1/2 = 1/2`.
example : mertensSum (5 / 2) = 0 ∧ moebiusDivSum (5 / 2) = 1 / 2 := by
  have hfl : ⌊(5 / 2 : ℝ)⌋₊ = 2 := by
    rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  have h1 : (μ 1 : ℝ) = 1 := by simp
  have h2 : (μ 2 : ℝ) = -1 := by
    rw [ArithmeticFunction.moebius_apply_prime Nat.prime_two]; norm_num
  unfold mertensSum moebiusDivSum
  rw [hfl, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide : 1 ≠ 2),
    Finset.sum_pair (by decide : 1 ≠ 2), h1, h2]
  norm_num

example : ∑ k ∈ Finset.Icc 1 684, |∑ n ∈ Finset.Icc 1 k, (μ n : ℝ)| = 2232 :=
  sum_abs_mertensSum_684
