/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.LogReciprocalSquareIntegral
import Mathlib.NumberTheory.ZetaValues

open MeasureTheory Set Real

-- At weight zero only the first logarithmic moment survives.
example {p : ℝ} (hp : 0 ≤ p) :
    (∫ x in Ioo (0 : ℝ) 1, x ^ p * -log x) = 1 / (p + 1) ^ 2 := by
  have h := (hasSum_weighted_reciprocal_sq_log_integral hp
    (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)).tsum_eq.symm
  rw [tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow hn])] at h
  simpa using h

-- At exponent zero and weight one the series is Basel's series, with its first nonzero term one.
example : (∫ x in Ioo (0 : ℝ) 1, -log x / (1 - x)) = π ^ 2 / 6 := by
  have h := hasSum_weighted_reciprocal_sq_log_integral (p := 0) le_rfl
    (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  have h' := (hasSum_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2)
    (g := π ^ 2 / 6) 1).mpr (by simpa using hasSum_zeta_two)
  simp only [zero_add, one_pow, one_mul, rpow_zero, Nat.cast_add, Nat.cast_one] at h h'
  exact h.unique h'

-- For a positive exponent the textbook interval integral is genuine, not a default zero.
example : IntervalIntegrable (fun x : ℝ ↦ x * -log x / (1 - x)) volume 0 1 ∧
    (∫ x in (0 : ℝ)..1, x * -log x / (1 - x)) = ∑' n : ℕ, 1 / ((n : ℝ) + 2) ^ 2 := by
  simpa [add_comm, add_left_comm, add_assoc, ← one_add_one_eq_two] using
    integral_log_div_one_sub_eq_tsum_shifted_squares (p := 1) zero_lt_one
