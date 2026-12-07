/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.SmoothNumbers.ReciprocalSumLowerBound
import Mathlib.Analysis.Complex.ExponentialBounds

open scoped BigOperators

example (P : Finset ℕ) :
    Real.log 1 ≤ ∑ n ∈ (Finset.Icc 1 1).filter (· ∈ Nat.factoredNumbers P), (n : ℝ)⁻¹ := by
  simpa only [Nat.floor_one, Nat.primesLE_one, Finset.empty_sdiff, Finset.prod_empty, mul_one] using
    Nat.log_mul_prod_one_sub_inv_le_sum_inv_factoredNumbers (x := 1) zero_le_one P

example (P : Finset ℕ) :
    Real.log 0 ≤ ∑ n ∈ (Finset.Icc 1 0).filter (· ∈ Nat.factoredNumbers P), (n : ℝ)⁻¹ := by
  simpa only [Nat.floor_zero, Nat.primesLE_zero, Finset.empty_sdiff, Finset.prod_empty, mul_one] using
    Nat.log_mul_prod_one_sub_inv_le_sum_inv_factoredNumbers (x := 0) le_rfl P

example : Real.log 3 * (1 / 3) ≤ 1 := by
  have h := Nat.log_mul_prod_one_sub_inv_le_sum_inv_factoredNumbers (x := 3) (by norm_num) ∅
  rw [show ⌊(3 : ℝ)⌋₊ = 3 by norm_num,
    Finset.sdiff_empty, show Nat.primesLE 3 = {2, 3} by decide,
    show (Finset.Icc 1 3).filter (· ∈ Nat.factoredNumbers ∅) = {1} by decide +kernel] at h
  norm_num [Finset.prod_insert] at h ⊢
  exact h

example : Real.log 3 * (2 / 3) ≤ (3 / 2 : ℝ) := by
  have h := Nat.log_mul_prod_one_sub_inv_le_sum_inv_factoredNumbers (x := 3) (by norm_num) {2, 4, 7}
  rw [show ⌊(3 : ℝ)⌋₊ = 3 by norm_num,
    show Nat.primesLE 3 \ ({2, 4, 7} : Finset ℕ) = {3} by decide,
    show (Finset.Icc 1 3).filter (· ∈ Nat.factoredNumbers {2, 4, 7}) = {1, 2} by decide +kernel] at h
  norm_num [Finset.sum_insert] at h ⊢
  exact h

example : (harmonic 4 : ℝ) ≤ (7 / 4) * (4 / 3) := by
  have h := Nat.harmonic_le_sum_inv_factoredNumbers_mul_sum_inv 4 {2}
  rw [show (Finset.Icc 1 4).filter (· ∈ Nat.factoredNumbers {2}) = {1, 2, 4} by decide +kernel,
    show (Finset.Icc 1 4).filter (· ∈ Nat.factoredNumbers (Nat.primesLE 4 \ {2})) =
      {1, 3} by decide +kernel] at h
  norm_num [Finset.sum_insert] at h ⊢

-- With no allowed primes, the reciprocal sum is 1 and the unweighted logarithm is larger.
example : ¬ Real.log 3 ≤ ∑ n ∈ (Finset.Icc 1 3).filter (· ∈ Nat.factoredNumbers ∅), (n : ℝ)⁻¹ := by
  rw [show (Finset.Icc 1 3).filter (· ∈ Nat.factoredNumbers ∅) = {1} by decide +kernel]
  norm_num
  exact lt_trans (by norm_num) Real.log_three_gt_d9
