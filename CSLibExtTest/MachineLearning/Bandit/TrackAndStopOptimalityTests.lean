/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.TrackAndStopOptimality
import Mathlib.Tactic

/-! # Two-arm tests of the Bernoulli Track-and-Stop expected-time guarantee -/

open MeasureTheory ProbabilityTheory Filter
open Cslib.MachineLearning.Bandit Cslib.MachineLearning.Bandit.TrackAndStop
open Cslib.MachineLearning.Bandit.BernoulliIdentificationInstance
open scoped ENNReal Topology

namespace CSLibExtTest.MachineLearning.Bandit.TrackAndStopOptimalityTests

private noncomputable def twoVariants : BernoulliIdentificationInstance 2 where
  prob := ![⟨1 / 3, by norm_num, by norm_num⟩, ⟨2 / 3, by norm_num, by norm_num⟩]
  interior a := by fin_cases a <;> norm_num
  best := 1
  uniqueBest a ha := by
    fin_cases a
    · change (⟨1 / 3, _⟩ : unitInterval) < ⟨2 / 3, _⟩
      exact Subtype.mk_lt_mk.2 (by norm_num)
    · exact absurd rfl ha

-- With a 5% risk budget the same policy stops almost surely and has finite expectation.
example : (∀ᵐ ω ∂trajectoryLaw twoVariants.bandit (optimalTrackingPolicy 2),
      chernoffTime 2 (1 / 20) ω < ⊤) ∧
    (∫⁻ ω, ENat.toENNReal (chernoffTime 2 (1 / 20) ω)
      ∂trajectoryLaw twoVariants.bandit (optimalTrackingPolicy 2)) < ⊤ := by
  have h := (optimalTracking_expected_sampleComplexity (by decide) twoVariants).1
    (1 / 20) (by constructor <;> norm_num)
  exact ⟨h.1, h.2.1⟩

-- In the same experiment arm zero is the wrong recommendation, with probability at most 5%.
example : (trajectoryLaw twoVariants.bandit (optimalTrackingPolicy 2)).real
    {ω | ∃ a : Fin 2, a ≠ twoVariants.best ∧ chernoffRecommendation (1 / 20) ω = some a} ≤
    1 / 20 :=
  ((optimalTracking_expected_sampleComplexity (by decide) twoVariants).1 (1 / 20)
    (by constructor <;> norm_num)).2.2

-- This is the expectation→limsup order, not an a.s. upper bound on individual stopping times.
example : limsup (fun δ : ℝ =>
    (∫⁻ ω, ENat.toENNReal (chernoffTime 2 δ ω)
      ∂trajectoryLaw twoVariants.bandit (optimalTrackingPolicy 2)).toReal / Real.log (1 / δ))
      (𝓝[>] 0) ≤ twoVariants.characteristicTime.toReal :=
  (optimalTracking_expected_sampleComplexity (by decide) twoVariants).2.1

-- The same two-arm ratio also has an eventual real upper bound, independently of its limsup.
example : IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) (fun δ : ℝ =>
    (∫⁻ ω, ENat.toENNReal (chernoffTime 2 δ ω)
      ∂trajectoryLaw twoVariants.bandit (optimalTrackingPolicy 2)).toReal / Real.log (1 / δ)) :=
  (optimalTracking_expected_sampleComplexity (by decide) twoVariants).2.2

end CSLibExtTest.MachineLearning.Bandit.TrackAndStopOptimalityTests
