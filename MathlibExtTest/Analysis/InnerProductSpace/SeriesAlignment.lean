/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.SeriesAlignment
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.NormNum

/-! # Real series, cancellation, and two noncollinear complex directions -/

open Set NormedSpace InnerProductGeometry

namespace SeriesAlignmentTest

local notation "dir" => NormedSpace.normalize

-- Lebl I v6.3, §2.5, Exercise 2.5.10, p. 98: absolute convergence bounds the modulus
-- of the real sum by the sum of the moduli (using Mathlib directly).
example (x : ℕ → ℝ) (hx : Summable (fun n ↦ |x n|)) : |∑' n, x n| ≤ ∑' n, |x n| :=
  by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := x) hx

private noncomputable abbrev alternating (n : ℕ) : ℝ := (-(1 / 2 : ℝ)) ^ n

private theorem alt_sum : HasSum alternating (2 / 3) := by
  convert hasSum_geometric_of_norm_lt_one (by norm_num : ‖-(1 / 2 : ℝ)‖ < 1) using 1; norm_num

private theorem alt_norm : HasSum (fun n ↦ ‖alternating n‖) 2 := by
  simpa [alternating, norm_pow] using
    (show HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) 2 by
      convert hasSum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1) using 1; norm_num)

-- A genuinely infinite example: total absolute mass 2 but sum 2/3. The positive direction
-- uniquely minimizes, with loss 8/3; the opposite direction has loss 16/3.
example : (∀ u : ℝ, ‖u‖ = 1 → ((∑' n, ‖alternating n‖ * ‖dir (alternating n) - u‖ ^ 2) =
      8 / 3 ↔ u = 1)) ∧ (∑' n, ‖alternating n‖ * ‖dir (alternating n) - (-1 : ℝ)‖ ^ 2) =
      16 / 3 := by
  constructor
  · intro u hu
    have H := (isLeast_series_alignment_loss alt_sum alt_norm).2 u hu
    norm_num [NormedSpace.normalize, Real.norm_eq_abs] at H ⊢
    exact H
  · have H := (hasSum_series_alignment_loss alt_sum alt_norm (u := (-1 : ℝ)) (by norm_num)).tsum_eq
    norm_num [NormedSpace.normalize, Real.norm_eq_abs] at H ⊢
    exact H

-- If total cancellation occurs, no direction is preferred even though the minimum is positive.
example : let x (i : Bool) : ℝ := if i then 1 else -1
          ∀ u : ℝ, ‖u‖ = 1 → (∑' i, ‖x i‖ * ‖dir (x i) - u‖ ^ 2) = 4 := by
  intro x u hu
  have hx : HasSum x 0 := by simpa [x, Fintype.sum_bool] using hasSum_fintype x
  have hM : HasSum (fun i ↦ ‖x i‖) 2 := by
    convert hasSum_fintype (fun i ↦ ‖x i‖) using 1; norm_num [x, Fintype.sum_bool]
  have H := ((isLeast_series_alignment_loss hx hM).2 u hu).mpr (Or.inl rfl)
  norm_num at H ⊢
  exact H

-- Two orthogonal vectors of lengths 3 and 4 sum to a vector of length 5.
private def legs (i : Bool) : ℂ := if i then 3 else 4 * Complex.I

private theorem leg_sum : HasSum legs (3 + 4 * Complex.I) := by
  simpa [legs, Fintype.sum_bool] using hasSum_fintype legs

private theorem leg_norm : HasSum (fun i ↦ ‖legs i‖) 7 := by
  convert hasSum_fintype (fun i ↦ ‖legs i‖) using 1; norm_num [legs, Fintype.sum_bool, norm_mul]

private theorem hypotenuse : ‖(3 + 4 * Complex.I : ℂ)‖ = 5 := by
  have h := Complex.sq_norm (3 + 4 * Complex.I)
  norm_num [Complex.normSq_apply] at h
  nlinarith [norm_nonneg (3 + 4 * Complex.I)]

-- The two orders of the off-diagonal pair both count. Each contributes 24, not 12.
example : (∑' i, ∑' j, ‖legs i‖ * ‖legs j‖ * ‖dir (legs j) - dir (legs i)‖ ^ 2) =
    48 := by
  have H := (hasSum_pairwise_series_dispersion leg_sum leg_norm).tsum_eq
  rw [hypotenuse] at H
  norm_num at H ⊢
  exact H

-- The zero family has zero alignment loss at every unit direction, with no divisions by zero.
example {u : ℂ} (hu : ‖u‖ = 1) : HasSum (fun _ : ℕ ↦ ‖(0 : ℂ)‖ * ‖dir (0 : ℂ) - u‖ ^ 2)
    0 := by
  have hz : HasSum (fun _ : ℕ ↦ ‖(0 : ℂ)‖) 0 := by simp
  have H := hasSum_series_alignment_loss (x := fun _ : ℕ ↦ (0 : ℂ)) hasSum_zero hz hu
  convert H using 1; simp

end SeriesAlignmentTest
