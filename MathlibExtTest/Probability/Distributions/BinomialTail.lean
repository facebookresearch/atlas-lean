/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.PoissonBinomial
import Mathlib.Tactic.NormNum

open MetaMathlibExt.BinomialTail ProbabilityTheory

-- At probability one, requiring two successes goes from impossible to certain on adding a trial.
example : binomTail 2 2 1 - binomTail 1 2 1 = 1 := by
  rw [binomTail_one_right (by decide : 2 ≤ 2), binomTail_of_lt (by decide : 1 < 2)]
  norm_num

private theorem one_trial_half : binomTail 1 1 (1 / 2) = 1 / 2 := by
  rw [binomTail_succ_trials 0 0, binomTail_of_lt (by decide : 0 < 1)]
  norm_num

-- A fair trial gives rates 1, 1/2 and 0 for cutoffs 0, 1 and 2, respectively.
example : binomTail 1 2 (1 / 2) < binomTail 1 1 (1 / 2) ∧
    binomTail 1 1 (1 / 2) < binomTail 1 0 (1 / 2) := by
  rw [binomTail_of_lt (by decide : 1 < 2), one_trial_half, binomTail_zero]
  norm_num

-- A second fair trial adds 1/4 to the probability of at least one success.
example : binomTail 1 1 (1 / 2) < binomTail 2 1 (1 / 2) := by
  rw [binomTail_succ_trials 1 0, one_trial_half]
  norm_num

-- Client: the strict increase starts at n = k - 1, where the tail is still zero.
example : binomTail 1 2 (1 / 2) < binomTail 2 2 (1 / 2) :=
  strictMonoOn_binomTail_trials (k := 2) (by decide)
    (show (1 / 2 : ℝ) ∈ Set.Ioo 0 1 by constructor <;> norm_num)
    (show 1 ∈ Set.Ici (2 - 1 : ℕ) by decide) (show 2 ∈ Set.Ici (2 - 1 : ℕ) by decide)
    (by decide : 1 < 2)

-- Client: the strict cutoff comparison includes the step from n to n + 1.
example : binomTail 1 2 (1 / 2) < binomTail 1 1 (1 / 2) :=
  strictAntiOn_binomTail_cutoff 1
    (show (1 / 2 : ℝ) ∈ Set.Ioo 0 1 by constructor <;> norm_num)
    (show 1 ∈ Set.Iic (1 + 1 : ℕ) by decide) (show 2 ∈ Set.Iic (1 + 1 : ℕ) by decide)
    (by decide : 1 < 2)

-- The constant-rate conversion also applies at the endpoint p = 1.
example : poissonBinomialTail (fun _ : Fin 2 ↦ (1 : ℝ)) 2 = 1 := by
  rw [poissonBinomialTail_const, binomTail_one_right (by decide : 2 ≤ 2)]
