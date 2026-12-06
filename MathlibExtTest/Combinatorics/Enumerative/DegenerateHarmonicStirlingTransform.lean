/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Enumerative.DegenerateHarmonicStirlingTransform

/-! # Small columns of the degenerate harmonic Stirling transform -/

open MetaMathlibExt PowerSeries

example : (∑ k ∈ Finset.Icc 2 3,
    (-1 : ℝ) ^ k * degenerateStirlingSecond 2 k 2 * degenerateHarmonicRank 2 2 3 (k - 1) /
      k.factorial) = 1 / 8 := by
  rw [degenerateHarmonicRank_stirlingSecond_sum (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 2) (by decide : 1 ≤ 2) (by decide : 2 ≤ 3)]
  norm_num [Nat.factorial]

example : (∑ k ∈ Finset.Icc 3 3,
    (-1 : ℝ) ^ k * degenerateStirlingSecond 2 k 3 * degenerateHarmonicRank 2 2 3 (k - 1) /
      k.factorial) = -(1 / 48) := by
  rw [degenerateHarmonicRank_stirlingSecond_sum (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 2) (by decide : 1 ≤ 3) (by decide : 3 ≤ 3)]
  norm_num [Nat.factorial]

example : degenerateStirlingSecond 2 3 2 = -3 := by
  norm_num [degenerateStirlingSecond, pow_two, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    degenerateExpSeries, coeff_one, generalizedFallingFactorial, Nat.factorial]

example : degenerateHarmonicRank 2 2 3 1 = 1 / 8 ∧
    degenerateHarmonicRank 2 2 3 2 = 1 / 8 := by
  have hc (j : ℕ) : Ring.choose (2 : ℝ) j = (Nat.choose 2 j : ℝ) := by
    change Ring.choose ((2 : ℕ) : ℝ) j = _
    rw [Ring.choose_natCast]
  constructor <;>
    norm_num [degenerateHarmonicRank, pow_succ, coeff_mul, coeff_one,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      degenerateHarmonicTerm, hc, Nat.choose]
