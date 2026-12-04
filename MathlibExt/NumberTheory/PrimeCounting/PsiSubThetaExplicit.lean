/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# An explicit bound for the difference of the Chebyshev functions

The proof is adapted from the Formal-Math repository's formalization of P. Dusart,
*Explicit estimates of some functions over primes* (2018),
Ramanujan J. **45**, 227–251 (doi:10.1007/s11139-016-9839-4).
-/

public section

namespace Chebyshev

open Finset Real

/-- For nonnegative `x`, the difference `ψ x - θ x` is at most `1.387 √x + 26 x^(1/3)`. -/
theorem psi_sub_theta_le_sqrt_add_cbrt {x : ℝ} (hx : 0 ≤ x) :
    psi x - theta x ≤ 1.387 * Real.sqrt x + 26 * x ^ (1 / 3 : ℝ) := by
  rcases lt_or_ge x 2 with hx2 | hx2
  · rw [psi_eq_zero_of_lt_two hx2, theta_eq_zero_of_lt_two hx2, sub_self]
    positivity
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx2
  have hxpos : 0 < x := zero_lt_one.trans_le hx1
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hlog4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
  have hlog4_le : log 4 ≤ 1.387 := by
    rw [hlog4]
    linarith only [log_two_lt_d9]
  have hlog4_nonneg : 0 ≤ log 4 := log_nonneg (by norm_num)
  rw [psi_eq_theta_add_sum_theta hx2, add_sub_cancel_left]
  let K : ℕ := ⌊log x / log 2⌋₊
  let f (k : ℕ) : ℝ := x ^ (1 / (k : ℝ))
  change ∑ k ∈ Icc 2 K, theta (f k) ≤ _
  have hsplit : ∑ k ∈ Icc 2 K, f k ≤ f 2 + (f 3 + ∑ k ∈ Icc 4 K, f k) := by
    calc
      _ ≤ ∑ k ∈ insert 2 (insert 3 (Icc 4 K)), f k := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro k hk
          simp only [mem_Icc, mem_insert] at hk ⊢
          omega
        · intro k _ _
          exact rpow_nonneg hx _
      _ = _ := by simp [sum_insert, mem_Icc]
  have hcard : ((Icc 4 K).card : ℝ) ≤ log x / log 2 := by
    calc
      _ ≤ (K : ℝ) := by
        norm_cast
        rw [Nat.card_Icc]
        omega
      _ ≤ _ := Nat.floor_le (div_nonneg (log_nonneg hx1) hlog2.le)
  have htail : ∑ k ∈ Icc 4 K, f k ≤ (log x / log 2) * x ^ (1 / 4 : ℝ) := by
    calc
      _ ≤ ∑ _ ∈ Icc 4 K, x ^ (1 / 4 : ℝ) := by
        apply sum_le_sum
        intro k hk
        exact rpow_le_rpow_of_exponent_le hx1
          (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (mem_Icc.mp hk).1))
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (rpow_nonneg hx _)
  have htail_log : log 4 * ((log x / log 2) * x ^ (1 / 4 : ℝ)) ≤ 24 * x ^ (1 / 3 : ℝ) := by
    calc
      _ = 2 * log x * x ^ (1 / 4 : ℝ) := by
        rw [hlog4]
        field
      _ ≤ 2 * (x ^ (1 / 12 : ℝ) / (1 / 12 : ℝ)) * x ^ (1 / 4 : ℝ) := by
        gcongr
        exact log_le_rpow_div hx (by norm_num)
      _ = 24 * (x ^ (1 / 12 : ℝ) * x ^ (1 / 4 : ℝ)) := by ring
      _ = _ := by
        rw [← rpow_add hxpos]
        norm_num
  have h2 : f 2 = Real.sqrt x := by norm_num [f, sqrt_eq_rpow]
  have h3 : f 3 = x ^ (1 / 3 : ℝ) := by norm_num [f]
  calc
    _ ≤ ∑ k ∈ Icc 2 K, log 4 * f k := sum_le_sum fun k _ ↦ theta_le_log4_mul_x (rpow_nonneg hx _)
    _ = log 4 * ∑ k ∈ Icc 2 K, f k := (mul_sum ..).symm
    _ ≤ log 4 * (Real.sqrt x + (x ^ (1 / 3 : ℝ) + (log x / log 2) * x ^ (1 / 4 : ℝ))) := by
      rw [← h2, ← h3]
      exact mul_le_mul_of_nonneg_left (hsplit.trans (by gcongr)) hlog4_nonneg
    _ ≤ _ := by
      have hsqrt := mul_le_mul_of_nonneg_right hlog4_le (sqrt_nonneg x)
      have hcbrt := mul_le_mul_of_nonneg_right hlog4_le (rpow_nonneg hx (1 / 3 : ℝ))
      linarith only [hsqrt, hcbrt, htail_log, rpow_nonneg hx (1 / 3 : ℝ)]

end Chebyshev
