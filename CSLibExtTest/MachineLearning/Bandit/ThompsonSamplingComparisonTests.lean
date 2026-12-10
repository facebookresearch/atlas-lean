/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.ThompsonSamplingComparison
public import Mathlib.Probability.Distributions.Bernoulli

@[expose] public section

open MeasureTheory ProbabilityTheory Set Cslib.MachineLearning.Bandit
open scoped ENNReal

namespace CSLibExtTest.MachineLearning.Bandit.ThompsonSamplingComparison

-- The reference arm draws either 0 or 1 while the competing arm draws the threshold itself.
-- This exercises the closed threshold on the competing arm, including equality at the cutoff.
noncomputable def twoArmLaws (p : unitInterval) (j : Fin 2) : Measure ℝ :=
  if j = 0 then bernoulliMeasure 1 0 p else Measure.dirac (1 / 2)

instance instIsProbabilityMeasureTwoArmLaws (p : unitInterval) (j : Fin 2) :
    IsProbabilityMeasure (twoArmLaws p j) := by
  unfold twoArmLaws
  split <;> infer_instance

theorem bernoulli_reference_comparison (p : unitInterval) :
    (unitInterval.toNNReal p : ℝ≥0∞) * Measure.pi (twoArmLaws p)
      {q | (∀ j, j ≠ 1 → q j < q 1) ∧ q 1 ≤ 1 / 2} ≤
    (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) * Measure.pi (twoArmLaws p)
      {q | (∀ j, j ≠ 0 → q j < q 0) ∧ q 1 ≤ 1 / 2} := by
  have H := thompson_threshold_play_comparison (twoArmLaws p) (i := 1) (b := 0) (by decide) (1 / 2)
  simpa only [twoArmLaws, ↓reduceIte, bernoulliMeasure_apply p measurableSet_Ioi,
    bernoulliMeasure_apply p measurableSet_Iic, mem_Ioi, mem_Iic,
    show (1 / 2 : ℝ) < 1 by norm_num, show ¬ (1 / 2 : ℝ) < 0 by norm_num,
    show ¬ (1 : ℝ) ≤ 1 / 2 by norm_num, show (0 : ℝ) ≤ 1 / 2 by norm_num] using H

end CSLibExtTest.MachineLearning.Bandit.ThompsonSamplingComparison
