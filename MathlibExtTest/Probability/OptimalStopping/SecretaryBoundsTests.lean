/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OptimalStopping.SecretaryBounds

/-!
# Tests for the finite-sample secretary bounds

The floor cutoff rejects nobody for one or two candidates, and one candidate for three.
The optimal win probability falls from `1` to `1/2`, then stays at `1/2` for three candidates.
-/

open MathlibExt.Probability.Secretary

private theorem two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by
  linarith [Real.exp_one_gt_d9]

private theorem exp_one_lt_three : Real.exp 1 < (3 : ℝ) := by
  linarith [Real.exp_one_lt_d9]

private theorem floor_cutoff_one : ⌊(1 : ℝ) / Real.exp 1⌋₊ = 0 := by
  apply Nat.floor_eq_zero.mpr
  exact (div_lt_one (Real.exp_pos 1)).mpr (by linarith [two_lt_exp_one])

private theorem floor_cutoff_two : ⌊(2 : ℝ) / Real.exp 1⌋₊ = 0 := by
  exact Nat.floor_eq_zero.mpr ((div_lt_one (Real.exp_pos 1)).mpr two_lt_exp_one)

private theorem floor_cutoff_three : ⌊(3 : ℝ) / Real.exp 1⌋₊ = 1 := by
  apply Nat.floor_eq_iff (by positivity) |>.mpr
  norm_num only [Nat.cast_one, one_add_one_eq_two]
  exact ⟨(le_div_iff₀ (Real.exp_pos 1)).mpr (by linarith [exp_one_lt_three]),
    (div_lt_iff₀ (Real.exp_pos 1)).mpr (by linarith [two_lt_exp_one])⟩

example : Real.exp (-1) - 1 ≤ winProb 1 1 := by
  simpa only [Nat.cast_one, floor_cutoff_one, zero_add, div_one] using
    (floor_div_exp_one_threshold_bound (n := 1) le_rfl).2

example : Real.exp (-1) - 1 / 2 ≤ winProb 2 1 := by
  simpa [floor_cutoff_two] using (floor_div_exp_one_threshold_bound (n := 2) (by decide)).2

example : Real.exp (-1) - 1 / 3 ≤ winProb 3 2 := by
  simpa [floor_cutoff_three] using (floor_div_exp_one_threshold_bound (n := 3) (by decide)).2

private theorem optimal_win_one : winProb 1 (optimalThreshold 1) = 1 := by
  rw [le_antisymm (optimalThreshold_le le_rfl) (one_le_optimalThreshold 1)]
  simp [winProb]

private theorem optimal_win_two : winProb 2 (optimalThreshold 2) = 1 / 2 := by
  have htail : harmonicTail 2 1 = 1 := by
    norm_num [harmonicTail_eq_add (show 1 < 2 by decide), harmonicTail]
  have hopt : optimalThreshold 2 = 1 := by
    refine le_antisymm (le_of_not_gt fun h => ?_) (one_le_optimalThreshold 2)
    have h' := one_lt_harmonicTail_of_lt_optimalThreshold le_rfl h
    rw [htail] at h'
    exact (lt_irrefl _ h')
  simp [winProb, hopt]

private theorem optimal_win_three : winProb 3 (optimalThreshold 3) = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · simpa [optimal_win_two] using winProb_optimalThreshold_le_of_le (m := 2) (n := 3)
      (by decide) (by decide)
  · have hp : winProb 3 2 = 1 / 2 := by
      norm_num [winProb, harmonicTail_eq_add (show 2 < 3 by decide), harmonicTail]
    rw [← hp]
    exact winProb_le_winProb_optimalThreshold (by decide) (by decide) (by decide)

example : winProb 2 (optimalThreshold 2) < winProb 1 (optimalThreshold 1) := by
  norm_num [optimal_win_one, optimal_win_two]

example : winProb 3 (optimalThreshold 3) = winProb 2 (optimalThreshold 2) := by
  rw [optimal_win_three, optimal_win_two]

example : Real.exp (-1) ≤ winProb 1 (optimalThreshold 1) :=
  exp_neg_one_le_winProb_optimalThreshold le_rfl

example : winProb 2 2 ≤ Real.exp (-1) + 1 / 2 :=
  winProb_le_exp_neg_one_add_one_div (by decide) le_rfl
