/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.TrackAndStop
import Mathlib.Tactic

public section

open Cslib.MachineLearning.Bandit Cslib.MachineLearning.Bandit.TrackAndStop

-- Two-arm risk does not pay for two competitors. At the tenth look and 5% error the
-- likelihood-ratio threshold is 400, not 800.
example : bernoulliThreshold 2 10 (1 / 20) = Real.log 400 := by
  norm_num [bernoulliThreshold]

-- There is no comparison that justifies a decision if an arm has never received a pull.
example {k : ℕ} (hk : 2 ≤ k) (δ : ℝ) (hδ : δ ∈ Set.Ioo 0 1) (b : Fin k)
    (ω : Trajectory k) (hnever : ∀ t, pullCount b (Trajectory.prefix t ω) = 0) :
    chernoffRecommendation δ ω = none := by
  rw [chernoffRecommendation_eq_none_iff]
  exact chernoffTime_eq_top_of_neverPulled hk hδ b ω hnever

private noncomputable def twoArmMeans (i : Fin 2) : unitInterval :=
  if i = 0 then ⟨1 / 3, by constructor <;> norm_num⟩ else ⟨2 / 3, by constructor <;> norm_num⟩

private noncomputable def twoArmExperiment : StochasticBandit 2 where
  law i := ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 (twoArmMeans i)
  isProbabilityMeasure_law _ := inferInstance

-- For a real two-arm instance with means 1/3 and 2/3, the event that the stopping rule
-- actually recommends the inferior first arm has probability at most 5%, for any policy.
example (π : Policy 2) :
    (trajectoryLaw twoArmExperiment π).real
      {ω | chernoffRecommendation (1 / 20) ω = some (0 : Fin 2)} ≤ 1 / 20 := by
  have hp (i : Fin 2) : (twoArmMeans i : ℝ) ∈ Set.Ioo 0 1 := by
    fin_cases i <;> norm_num [twoArmMeans, Set.mem_Ioo]
  have hb (i : Fin 2) (hi : i ≠ 1) : twoArmMeans i < twoArmMeans 1 := by
    fin_cases i <;> norm_num [twoArmMeans, Subtype.mk_lt_mk] at *
  have h := chernoffRecommendation_error_le (δ := 1 / 20) (by decide : 2 ≤ 2)
    twoArmExperiment π (fun _ => rfl) hp 1 hb (by constructor <;> norm_num)
  refine le_trans (MeasureTheory.measureReal_mono (s₂ := {ω : Trajectory 2 |
    ∃ a : Fin 2, a ≠ 1 ∧ chernoffRecommendation (1 / 20) ω = some a}) ?_
    (MeasureTheory.measure_ne_top _ _)) h
  intro ω hω
  exact ⟨(0 : Fin 2), by decide, hω⟩
