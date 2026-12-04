/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LinearBirthDeathTransition
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Tests for the transition probabilities of the linear birth–death process: at `b = d = 1`,
`t = 1`, Kendall's law from one individual is `1/2, 1/4, 1/8, …`, two founders die out with
probability `α² = 1/4` and leave one survivor with probability `1/4`, the law has total mass `1`
and survival mass `3/4`; at `b = 2`, `d = 1`, `t = ln 2` (`e^{(b-d)t} = 2`), the extinction
probability is `1/3`, `p(1 → 1) = 2/9`, three founders have mean size `3 · 2 = 6`, and the
conditioned size of Eq. (2) is `Ñ = 1 · 2 / (1 - 1/3) = 3` from one founder and `0` from none. -/

public section

open Real MathlibExt.Probability.LinearBirthDeath

namespace MathlibExtTest.Probability.BranchingProcess.LinearBirthDeathTransition

/-! ### Balanced rates `b = d = 1` at `t = 1` -/

-- Kendall's law from one individual: `p(1 → 0, 1) = 1/2` and `p(1 → n + 1, 1) = 1 / 2^{n+2}`.
theorem balanced_one_zero : transitionProb 1 1 1 1 0 = 1 / 2 :=
  (transitionProb_one_zero_balanced 1 1).trans (by norm_num)

theorem balanced_one_succ (n : ℕ) : transitionProb 1 1 1 1 (n + 1) = 1 / 2 ^ (n + 2) := by
  rw [transitionProb_one_succ_balanced 1 1 (by norm_num) n]
  norm_num

-- Two founders: extinction `α² = 1/4`, and one survivor with probability
-- `2 p(1 → 0) p(1 → 1) = 2 · 1/2 · 1/4 = 1/4`.
theorem balanced_two : transitionProb 1 1 1 2 0 = 1 / 4 ∧ transitionProb 1 1 1 2 1 = 1 / 4 := by
  have h0 : transitionProb 1 1 1 1 0 = 1 / 2 := balanced_one_zero
  have h1 : transitionProb 1 1 1 1 1 = 1 / 4 := (balanced_one_succ 0).trans (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [transitionProb_zero_right, ← transitionProb_one_zero, h0]
    norm_num
  · change ∑ ij ∈ Finset.antidiagonal 1, prob 1 1 1 ij.1 * transitionProb 1 1 1 1 ij.2 = 1 / 4
    rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      zero_add, ← transitionProb_one_left, ← transitionProb_one_left, h0, h1]
    norm_num

-- The law from two founders has total mass `1`, and survival mass `1 - 1/4 = 3/4`.
example : HasSum (transitionProb 1 1 1 2) 1 ∧
    HasSum (fun k ↦ transitionProb 1 1 1 2 (k + 1)) (3 / 4) := by
  refine ⟨hasSum_transitionProb (by norm_num) (by norm_num) (by norm_num) 2, ?_⟩
  have h := hasSum_transitionProb_succ (b := 1) (d := 1) (t := 1) (by norm_num) (by norm_num)
    (by norm_num) 2
  rwa [balanced_two.1, show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at h

-- Extinction from `x` founders is never certain at a finite time: `(1/2)^5 < 1`.
example : transitionProb 1 1 1 5 0 < 1 :=
  transitionProb_zero_right_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### Unequal rates `b = 2`, `d = 1` at `t = ln 2` -/

theorem growth_exp : exp ((2 - 1) * log 2) = 2 := by
  rw [show ((2 : ℝ) - 1) * log 2 = log 2 by ring, exp_log (by norm_num)]

-- `e^{(b-d)t} = 2`: `p(1 → 0) = 1 · 1 / (4 - 1) = 1/3` and `p(1 → 1) = 1² · 2 / 3² = 2/9`.
example : transitionProb 2 1 (log 2) 1 0 = 1 / 3 ∧ transitionProb 2 1 (log 2) 1 1 = 2 / 9 := by
  have h0 := transitionProb_one_zero_of_ne (b := 2) (d := 1) (t := log 2) (by norm_num)
  have h1 := transitionProb_one_succ_of_ne (b := 2) (d := 1) (t := log 2) (by norm_num)
    (log_nonneg (by norm_num)) (by norm_num) 0
  rw [growth_exp] at h0 h1
  exact ⟨h0.trans (by norm_num), h1.trans (by norm_num)⟩

-- Three founders: the mean size is `3 e^{(b-d)t} = 6`.
example : HasSum (fun y : ℕ ↦ (y : ℝ) * transitionProb 2 1 (log 2) 3 y) 6 := by
  have h := hasSum_mul_transitionProb (b := 2) (d := 1) (t := log 2) (by norm_num) (by norm_num)
    (log_nonneg (by norm_num)) 3
  rwa [growth_exp, show ((3 : ℕ) : ℝ) * 2 = 6 by norm_num] at h

-- Eq. (2) from one founder, with distinct `(b, d, t, x) = (2, 1, ln 2, 1)`:
-- `Ñ = x e^{(b-d)t} / (1 - p(1 → 0)) = 1 · 2 / (1 - 1/3) = 3`.
example : conditionedSize 2 1 (log 2) 1 = 3 := by
  have h0 := transitionProb_one_zero_of_ne (b := 2) (d := 1) (t := log 2) (by norm_num)
  rw [growth_exp] at h0
  rw [conditionedSize, growth_exp, h0]
  norm_num

-- With no founders (`x = 0`) the conditioned size is `0`.
example : conditionedSize 2 1 (log 2) 0 = 0 := by
  simp [conditionedSize]

end MathlibExtTest.Probability.BranchingProcess.LinearBirthDeathTransition
