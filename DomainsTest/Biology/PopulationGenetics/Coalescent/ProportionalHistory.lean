/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Domains.Biology.PopulationGenetics.Coalescent.ProportionalHistory

open MeasureTheory ProbabilityTheory Set
open MathlibExt.Biology.PopulationGenetics.Coalescent.ProportionalHistory

-- At one locus an observation exactly at the cutoff is classified as the smaller history.
example (c : ℝ) : (fun _ : Fin 1 ↦ cutoff 1 c) ∉ baselineRegion 1 c := by
  simp [baselineRegion]

-- With two loci and scale 1/2, the cutoff on the sum is `2 log 2`.
example : cutoff 2 (1 / 2) = 2 * Real.log 2 := by
  norm_num [cutoff]
  ring

-- A rule that always announces the baseline has accuracy 1/2 under equal priors.
example : accuracy 1 (1 / 2) univ = 1 / 2 := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure (observationLaw 1 1) := by
    unfold observationLaw
    infer_instance
  simp [accuracy]

-- Scale 1/2 gives the one-locus success probability (1/2 + 1 - 1/4) / 2.
example : accuracy 1 (1 / 2) (baselineRegion 1 (1 / 2)) = 5 / 8 := by
  obtain ⟨_, _, _, _, _, h⟩ := bayes_optimal_discrimination Nat.one_pos
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  rw [h, show (1 / 2 : ℝ) / (1 - 1 / 2) = 1 by norm_num,
    show (1 : ℝ) / (1 - 1 / 2) = 2 by norm_num]
  norm_num [Real.rpow_two]
