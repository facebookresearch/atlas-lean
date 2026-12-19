/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.ApproximateDependencyFading
import Mathlib.Tactic.NormNum

open Filter Topology

private noncomputable def weight (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ j * (1 / 4)
private noncomputable def state (k _ : ℕ) : ℝ := (1 / 2 : ℝ) ^ k

private theorem halfSeries : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private theorem weight_summable : Summable weight := halfSeries.mul_right (1 / 4)

private theorem weight_sum : (∑' j, weight j) = 1 / 2 := by
  change (∑' j, (1 / 2 : ℝ) ^ j * (1 / 4)) = 1 / 2
  rw [halfSeries.tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

-- Every row uses all coordinates from its starting coordinate onward.
example (j : ℕ) : 0 < weight j := by
  unfold weight
  positivity

example (i : ℕ) : Tendsto (fun k ↦ state k i) atTop (𝓝 0) := by
  apply tendsto_zero_of_summable_dependency_kernel (fun a j : ℕ ↦ a + j) (fun _ ↦ weight)
    state (fun _ _ ↦ 0) (ρ := 1 / 2) (B := 1) (by norm_num) (by norm_num) (by norm_num)
  · intro k j
    change |(1 / 2 : ℝ) ^ k| ≤ 1
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  · intro a j
    unfold weight
    positivity
  · intro a
    exact weight_summable
  · intro a
    rw [weight_sum]
  · intro k a
    change |(1 / 2 : ℝ) ^ (k + 1)| ≤ (∑' j, weight j * |(1 / 2 : ℝ) ^ k|) + |(0 : ℝ)|
    rw [weight_summable.tsum_mul_right, weight_sum, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity), abs_zero, add_zero, pow_succ, mul_comm]
  · intro a
    exact tendsto_const_nhds
