/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.StatisticalExperiment
import Mathlib.Analysis.Real.Cardinality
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

/-- Point masses at every real number. -/
private noncomputable def diracFamily : StatisticalExperiment ℝ ℝ where
  law x := ⟨Measure.dirac x, inferInstance⟩
  nonempty := ⟨0⟩

-- No σ-finite measure dominates the point masses at all real numbers.
example : ¬ diracFamily.IsDominated := by
  rintro ⟨μ, hμ, hac⟩
  have := hμ
  have hpos : ∀ x : ℝ, 0 < μ {x} := fun x => by
    refine pos_iff_ne_zero.mpr fun h0 => ?_
    have h1 := hac x h0
    simp [diracFamily] at h1
  have hc := Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ)
    (fun x : ℝ => measurableSet_singleton x)
    (fun x y hxy => Set.disjoint_singleton.mpr hxy)
  exact Cardinal.not_countable_real (by simpa [hpos] using hc)

-- The point mass at `false` is not in the L-space of the point mass at `true`.
example : (Measure.dirac false).toSignedMeasure ∉ pointExperiment.lSpace := by
  rintro ⟨θ, c, -, -, hac⟩
  have hs : MeasurableSet ({false} : Set Bool) := measurableSet_singleton _
  have h0 : (Measure.sum fun j => (c j : ℝ≥0∞) •
      ((pointExperiment.law (θ j) : Measure Bool))).toENNRealVectorMeasure {false} = 0 := by
    rw [Measure.toENNRealVectorMeasure_apply_measurable hs, Measure.sum_apply _ hs]
    simp [pointExperiment]
  have h := hac h0
  rw [Measure.toSignedMeasure_apply_measurable hs] at h
  simp at h

/-- Two laws, the point masses at `true` and at `false`. -/
private noncomputable def twoPoint : StatisticalExperiment Bool Bool where
  law b := ⟨Measure.dirac b, inferInstance⟩
  nonempty := ⟨true⟩

-- A signed measure charging both points needs a combination of both laws.
example : (Measure.dirac true + Measure.dirac false : Measure Bool).toSignedMeasure ∈
    twoPoint.lSpace := by
  refine ⟨fun j => decide (j = 0), fun j => (1 : ℝ≥0) / 2 / 2 ^ j, fun _ => by positivity,
    tsum_weights, VectorMeasure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [Measure.toENNRealVectorMeasure_apply_measurable hs, Measure.sum_apply _ hs,
    tsum_eq_zero_iff] at h0
  have ht : true ∉ s := by simpa [twoPoint, Measure.dirac_apply' _ hs] using h0 0
  have hf : false ∉ s := by simpa [twoPoint, Measure.dirac_apply' _ hs] using h0 1
  have hs0 : s = ∅ := by
    ext b
    cases b <;> simp [ht, hf]
  subst hs0
  simp

end MathlibExtTest.Probability.Statistics.StatisticalExperiment
