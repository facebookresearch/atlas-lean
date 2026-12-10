/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.GaussianIdentificationCharacteristicTime

public section

open MeasureTheory Cslib.MachineLearning.Bandit
open scoped ENNReal

namespace CSLibExtTest.MachineLearning.Bandit.IdentificationCharacteristicTimeTests

-- With only one possible winner the alternative class is empty: no samples are needed.
example (μ : BernoulliIdentificationInstance 1) : μ.characteristicTime = 0 := by
  let : IsEmpty {l : BernoulliIdentificationInstance 1 // l.best ≠ μ.best} :=
    ⟨fun l ↦ l.property (Subsingleton.elim _ _)⟩
  simp [BernoulliIdentificationInstance.characteristicTime, identificationCharacteristicTime]

-- A concrete separated two-arm instance uses the Bernoulli parameter as the reward mean.
private noncomputable def exampleInstance : BernoulliIdentificationInstance 2 where
  prob := ![⟨3/4, by constructor <;> norm_num⟩, ⟨1/4, by constructor <;> norm_num⟩]
  interior a := by fin_cases a <;> norm_num
  best := 0
  uniqueBest a h := by fin_cases a <;> norm_num at *

example : exampleInstance.bandit.mean 0 - exampleInstance.bandit.mean 1 = 1/2 := by
  simp [BernoulliIdentificationInstance.mean_bandit, exampleInstance]; norm_num

-- A one-arm procedure can stop at time zero on every instance and never err.
theorem oneArmIdentification (π : Policy 1) (δ : unitInterval) :
    IsCorrectBernoulliIdentification π (fun _ ↦ 0) (fun _ ↦ 0) δ where
  stopping := isStoppingTime_const (observationFiltration 1) 0
  observed := measurable_const
  finite _ := ae_of_all _ fun _ ↦ WithTop.zero_ne_top
  error μ := by simp [Subsingleton.elim μ.best 0, δ.2.1]

-- A unit gap and a doubled gap give identification times eight and two, respectively.
example : GaussianMeanPair.characteristicTime ⟨(1, 0), by norm_num⟩ = 8 := by
  rw [GaussianMeanPair.characteristicTime_eq _ (by norm_num)]; norm_num

example : GaussianMeanPair.characteristicTime ⟨(2, 0), by norm_num⟩ = 2 := by
  rw [GaussianMeanPair.characteristicTime_eq _ (by norm_num)]; norm_num

end CSLibExtTest.MachineLearning.Bandit.IdentificationCharacteristicTimeTests
