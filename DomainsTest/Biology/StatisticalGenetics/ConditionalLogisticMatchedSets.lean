/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.ConditionalLogisticMatchedSets
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for the conditional MLE for 1:1 matching
-/

@[expose] public section

namespace DomainsTest.Biology.StatisticalGenetics.ConditionalLogisticMatchedSets

open WantedExt.Biology.StatisticalGenetics.ConditionalLogisticMatchedSetsWanted

-- For discordant counts (2, 1), evaluate the likelihood at slope 0 and at the fit `log 2`.
private theorem logLik_two_one_at_zero : pairedConditionalLogLik 2 1 0 = Real.log (1 / 8) := by
  simp only [pairedConditionalLogLik, Real.exp_zero]
  norm_num
  rw [two_mul, ← Real.log_mul (x := 1 / 2) (y := 1 / 2) (by norm_num) (by norm_num),
    ← Real.log_mul (x := 1 / 2 * (1 / 2)) (y := 1 / 2) (by norm_num) (by norm_num)]
  norm_num

private theorem logLik_two_one_at_max :
    pairedConditionalLogLik 2 1 (Real.log 2) = Real.log (4 / 27) := by
  simp only [pairedConditionalLogLik, Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
  norm_num
  rw [two_mul, ← Real.log_mul (x := 2 / 3) (y := 2 / 3) (by norm_num) (by norm_num),
    ← Real.log_mul (x := 2 / 3 * (2 / 3)) (y := 1 / 3) (by norm_num) (by norm_num)]
  norm_num

-- The fit beats slope 0, computed independently of the maximizer theorem.
example : pairedConditionalLogLik 2 1 0 < pairedConditionalLogLik 2 1 (Real.log 2) := by
  rw [logLik_two_one_at_zero, logLik_two_one_at_max]
  exact Real.log_lt_log (by norm_num) (by norm_num)

-- Client example: slope 0 is below the fit for counts (2, 1).
example : pairedConditionalLogLik 2 1 0 ≤ pairedConditionalLogLik 2 1 (Real.log 2) := by
  simpa using (pairedConditionalLogLik_max (n₁₀ := 2) (n₀₁ := 1) (by decide) (by decide) 0).1

-- Client example: equality holds only at the fit.
example {β : ℝ} (h : pairedConditionalLogLik 2 1 β = pairedConditionalLogLik 2 1 (Real.log 2)) :
    β = Real.log 2 := by
  have hmax := pairedConditionalLogLik_max (n₁₀ := 2) (n₀₁ := 1) (by decide) (by decide) β
  have hcast : ((2 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 2 := by norm_num
  rw [hcast] at hmax
  exact hmax.2.mp h

-- Client example: with counts (1, 3) the fit `log (1/3)` is a negative slope.
example : pairedConditionalLogLik 1 3 0 ≤ pairedConditionalLogLik 1 3 (Real.log (1 / 3)) := by
  simpa using (pairedConditionalLogLik_max (n₁₀ := 1) (n₀₁ := 3) (by decide) (by decide) 0).1

-- The fit is strictly better than slope 0, combining both parts of the theorem.
example : pairedConditionalLogLik 2 1 0 < pairedConditionalLogLik 2 1 (Real.log 2) := by
  have hpos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hmax := pairedConditionalLogLik_max (n₁₀ := 2) (n₀₁ := 1) (by decide) (by decide) 0
  have hcast : ((2 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 2 := by norm_num
  rw [hcast] at hmax
  exact lt_of_le_of_ne hmax.1 (fun heq => ne_of_lt hpos (hmax.2.mp heq))

end DomainsTest.Biology.StatisticalGenetics.ConditionalLogisticMatchedSets
