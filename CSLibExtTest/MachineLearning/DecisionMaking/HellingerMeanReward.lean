/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.DecisionMaking.HellingerMeanReward

/-!
# Tests for `CSLibExt.MachineLearning.DecisionMaking.HellingerMeanReward`

* Any two laws of a reward in `[0, 1]` with an observation are the laws of two constant models at
  a decision, so the bound holds for the laws themselves.
* For the constant models that pay reward `0` and reward `1`, with no observation, the mean
  rewards differ by `1`, the total variation distance between the two point masses is `1`, and
  the bound gives `1 ≤ √2 d_Hell`.
-/

namespace CSLibExtTest.MachineLearning.DecisionMaking.HellingerMeanReward

open MeasureTheory ProbabilityTheory Cslib.MachineLearning.DecisionMaking
open MathlibExt.Probability.HellingerDistance MathlibExt.Probability.TotalVariationDistance

variable {O : Type*} [MeasurableSpace O]

/-- The model with one decision whose law is `P`. -/
noncomputable def constModel (P : Measure (ℝ × O)) [IsProbabilityMeasure P] : Model Unit O where
  kernel := Kernel.const Unit P
  isMarkovKernel_kernel := inferInstance

-- The bound for two laws of a reward in `[0, 1]` with an observation.
example (P Q : Measure (ℝ × O)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : ∀ᵐ x ∂P, x.1 ∈ Set.Icc (0 : ℝ) 1) (hQ : ∀ᵐ x ∂Q, x.1 ∈ Set.Icc (0 : ℝ) 1) :
    |∫ x, x.1 ∂P - ∫ x, x.1 ∂Q| ≤ totalVariationDist P Q ∧
      totalVariationDist P Q ≤ √2 * hellingerDist P Q :=
  abs_meanReward_sub_le_totalVariationDist_and_le (M := constModel P) (M' := constModel Q)
    (π := ()) hP hQ

/-- The model with one decision that pays reward `r`, with no observation. -/
noncomputable def pays (r : ℝ) : Model Unit Unit := constModel (Measure.dirac (r, ()))

theorem meanReward_pays (r : ℝ) : (pays r).meanReward () = r := by
  simp [Model.meanReward, pays, constModel]

-- For rewards `0` and `1`, the mean rewards differ by `1`, as much as the total variation distance.
example : |(pays 0).meanReward () - (pays 1).meanReward ()| =
    totalVariationDist ((pays 0).kernel ()) ((pays 1).kernel ()) := by
  rw [meanReward_pays, meanReward_pays]
  simp only [pays, constModel, Kernel.const_apply]
  rw [totalVariationDist_dirac]
  norm_num

-- The bound applies to them: `1 ≤ √2 d_Hell`.
example : 1 ≤ √2 * hellingerDist ((pays 0).kernel ()) ((pays 1).kernel ()) := by
  have h := abs_meanReward_sub_le_totalVariationDist_and_le (M := pays 0) (M' := pays 1)
    (π := ()) (by simp [pays, constModel]) (by simp [pays, constModel])
  rw [meanReward_pays, meanReward_pays] at h
  norm_num at h
  linarith [h.1, h.2]

end CSLibExtTest.MachineLearning.DecisionMaking.HellingerMeanReward
