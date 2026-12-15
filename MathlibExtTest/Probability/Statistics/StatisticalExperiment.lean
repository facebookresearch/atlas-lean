/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.StatisticalExperiment
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Count

open MeasureTheory MathlibExt.Probability.Statistics
open scoped NNReal ENNReal

namespace MathlibExtTest.Probability.Statistics.StatisticalExperiment

/-- One law, the point mass at `true`. -/
private noncomputable def pointExperiment : StatisticalExperiment Unit Bool where
  law _ := ⟨Measure.dirac true, inferInstance⟩
  nonempty := ⟨()⟩

-- A single point mass dominates itself.
example : pointExperiment.IsDominated :=
  ⟨Measure.dirac true, inferInstance, fun _ => Measure.AbsolutelyContinuous.rfl⟩

-- On a countable sample space with measurable points, counting measure dominates every
-- experiment.
example {Θ 𝓧 : Type*} [MeasurableSpace 𝓧] [MeasurableSingletonClass 𝓧] [Countable 𝓧]
    (E : StatisticalExperiment Θ 𝓧) : E.IsDominated :=
  ⟨Measure.count, inferInstance, fun _ => Measure.AbsolutelyContinuous.mk fun s hs hcount => by
    rw [Measure.count_eq_zero_iff] at hcount
    simp [hcount]⟩

/-- Positive weights `1 / 2 / 2 ^ j` summing to one. -/
private theorem tsum_weights : ∑' j : ℕ, ((1 : ℝ≥0) / 2 / 2 ^ j) = 1 := by
  rw [← NNReal.coe_inj, NNReal.coe_tsum]
  push_cast
  exact tsum_geometric_two' 1

-- The zero signed measure lies in every L-space.
example {Θ 𝓧 : Type*} [MeasurableSpace 𝓧] (E : StatisticalExperiment Θ 𝓧) :
    (0 : SignedMeasure 𝓧) ∈ E.lSpace :=
  ⟨fun _ => E.nonempty.some, fun j => (1 : ℝ≥0) / 2 / 2 ^ j, fun _ => by positivity,
    tsum_weights, VectorMeasure.AbsolutelyContinuous.zero _⟩

-- Each law, as a signed measure, lies in the L-space: take every `θ_j = θ`.
example {Θ 𝓧 : Type*} [MeasurableSpace 𝓧] (E : StatisticalExperiment Θ 𝓧) (θ : Θ) :
    (E.law θ : Measure 𝓧).toSignedMeasure ∈ E.lSpace := by
  refine ⟨fun _ => θ, fun j => (1 : ℝ≥0) / 2 / 2 ^ j, fun _ => by positivity,
    tsum_weights, VectorMeasure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [Measure.toENNRealVectorMeasure_apply_measurable hs, Measure.sum_apply _ hs,
    tsum_eq_zero_iff] at h0
  have h := h0 0
  simp only [smul_apply, smul_eq_mul, mul_eq_zero] at h
  rcases h with h | h
  · norm_num at h
  · rw [Measure.toSignedMeasure_apply_measurable hs, measureReal_def, h, ENNReal.toReal_zero]

end MathlibExtTest.Probability.Statistics.StatisticalExperiment
