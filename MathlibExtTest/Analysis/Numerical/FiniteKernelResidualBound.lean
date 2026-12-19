/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.FiniteKernelResidualBound
import Mathlib.Tactic.NormNum

open BigOperators

private def rows (i : Bool) : Finset Bool := {!i}
private noncomputable def weight : Bool → ℝ
  | false => 4
  | true => 1
private noncomputable def gain : Bool → ℝ
  | false => 2
  | true => 1 / 8
private noncomputable def K := clippedAffineKernel rows (fun i _ ↦ gain i)
  (fun _ ↦ (20 : ℝ)) (fun _ ↦ 0)

private theorem weight_nonneg (i : Bool) : 0 ≤ weight i := by cases i <;> norm_num [weight]
private theorem gain_nonneg (i : Bool) : 0 ≤ gain i := by cases i <;> norm_num [gain]

private theorem weighted_step (i : Bool) :
    (∑ j ∈ rows i, gain i * weight j) = (1 / 2 : ℝ) * weight i := by
  cases i <;> norm_num [rows, gain, weight]

private theorem positive_residual (i : Bool) : |weight i - K weight i| = (1 / 2 : ℝ) * weight i := by
  unfold K
  rw [clippedAffineKernel_apply]
  cases i <;> norm_num [rows, gain, weight, min_def]

private theorem zero_step (i : Bool) : K (fun _ ↦ 0) i = 0 := by
  unfold K
  rw [clippedAffineKernel_apply]
  norm_num [rows, min_def]

-- The amplifying row has mass two, yet the weighted factor is one half.
example : 1 < ∑ _j ∈ rows false, gain false := by norm_num [rows, gain]

-- The estimate is attained, since the two residuals are half the weight and zero.
example (i : Bool) :
    |weight i - (0 : ℝ)| = (((1 / 2 : ℝ) + 0) / (1 - 1 / 2)) * weight i := by
  apply le_antisymm
  · refine abs_sub_le_of_clipped_kernel_residuals rows (fun j _ ↦ gain j)
      (fun _ ↦ 20) (fun _ ↦ 0) weight weight (fun _ ↦ 0) (fun j _ _ ↦ gain_nonneg j)
      weight_nonneg (ρ := 1 / 2) (ε := 1 / 2) (δ := 0) (K := 1)
      (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
      (fun j ↦ (weighted_step j).le) ?_ (fun j ↦ (positive_residual j).le) ?_ i
    · intro j
      rw [sub_zero, abs_of_nonneg (weight_nonneg j), one_mul]
    · intro j
      change |(0 : ℝ) - K (fun _ ↦ 0) j| ≤ 0 * weight j
      rw [zero_step, sub_zero, abs_zero, zero_mul]
  · rw [sub_zero, abs_of_nonneg (weight_nonneg i)]
    norm_num
