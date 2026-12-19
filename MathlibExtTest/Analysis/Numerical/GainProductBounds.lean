/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.GainProductBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Filter Topology BigOperators

-- Two gains of three quarters still retain at least half of the initial value.
example : (1 / 2 : ℝ) ≤ ∏ _ ∈ Finset.range 2, (3 / 4 : ℝ) := by
  have lower := one_sub_gain_loss_sum_le_prod (fun _ ↦ (3 / 4 : ℝ))
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) 2
  norm_num at lower ⊢

private noncomputable def zeroThenHalf (n : ℕ) : ℝ := if n = 0 then 0 else 1 / 2

private theorem zeroThenHalf_nonneg (n : ℕ) : 0 ≤ zeroThenHalf n := by
  by_cases h : n = 0 <;> norm_num [zeroThenHalf, h]

private theorem zeroThenHalf_le_half (n : ℕ) : zeroThenHalf n ≤ 1 / 2 := by
  by_cases h : n = 0 <;> norm_num [zeroThenHalf, h]

-- The initial zero is permitted, and the conclusion applies even to restarts after it.
example (N : ℕ) : Tendsto (fun n ↦ ∏ k ∈ Finset.range n, zeroThenHalf (N + k)) atTop (𝓝 0) := by
  have bound (n : ℕ) : (n : ℝ) / 2 ≤ ∑ k ∈ Finset.range n, (1 - zeroThenHalf k) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      linarith [zeroThenHalf_le_half n]
  have div : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, (1 - zeroThenHalf k)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    obtain ⟨M, hM⟩ := exists_nat_ge (2 * b)
    refine eventually_atTop.mpr ⟨M, fun n hn ↦ ?_⟩
    have cast : (M : ℝ) ≤ n := by exact_mod_cast hn
    linarith [bound n]
  exact (restarted_gainProduct_tendsto_zero_iff_divergent_loss zeroThenHalf
    zeroThenHalf_nonneg (fun n ↦ (zeroThenHalf_le_half n).trans (by norm_num))).mpr div N
