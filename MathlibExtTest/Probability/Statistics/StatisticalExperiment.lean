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

/-- The point masses at all points of `𝓧`, indexed by the points. -/
private noncomputable def diracOn (𝓧 : Type*) [MeasurableSpace 𝓧] [Nonempty 𝓧] :
    StatisticalExperiment 𝓧 𝓧 where
  law x := ⟨Measure.dirac x, inferInstance⟩
  nonempty := inferInstance

/-- On a space with measurable points and uncountably many of them, no σ-finite measure
dominates the point masses at all points, as it charges at most countably many disjoint sets.
Counting measure dominates them, so the σ-finiteness in `IsDominated` matters; and each single
point mass dominates itself, so the quantifier over every parameter matters too. -/
private theorem not_isDominated_diracOn {𝓧 : Type*} [MeasurableSpace 𝓧]
    [MeasurableSingletonClass 𝓧] [Nonempty 𝓧] (h : ¬ (Set.univ : Set 𝓧).Countable) :
    ¬ (diracOn 𝓧).IsDominated := by
  rintro ⟨μ, hμ, hac⟩
  have := hμ
  have hpos : ∀ x : 𝓧, 0 < μ {x} := by
    intro x
    rw [pos_iff_ne_zero]
    intro h0
    have h1 := hac x h0
    simp [diracOn] at h1
  have hc : Set.Countable {x : 𝓧 | 0 < μ {x}} :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun x => measurableSet_singleton x)
      (fun x y hxy => Set.disjoint_singleton.mpr hxy)
  apply h
  convert hc using 1
  exact (Set.eq_univ_of_forall hpos).symm

example : ¬ (diracOn ℝ).IsDominated := not_isDominated_diracOn Cardinal.not_countable_real

/-- The point masses at the even numbers, indexed by their halves. -/
private noncomputable def evens : StatisticalExperiment ℕ ℕ where
  law n := ⟨Measure.dirac (2 * n), inferInstance⟩
  nonempty := ⟨0⟩

-- The L-space is not every signed measure: no law charges the odd number `1`.
example : (Measure.dirac 1 : Measure ℕ).toSignedMeasure ∉ evens.lSpace := by
  rintro ⟨θ, c, -, -, hac⟩
  have hs : MeasurableSet ({1} : Set ℕ) := measurableSet_singleton _
  have h0 : (Measure.sum fun j => (c j : ℝ≥0∞) •
      ((evens.law (θ j) : Measure ℕ))).toENNRealVectorMeasure {1} = 0 := by
    rw [Measure.toENNRealVectorMeasure_apply_measurable hs, Measure.sum_apply _ hs,
      tsum_eq_zero_iff]
    intro j
    have hj : 2 * θ j ≠ 1 := by omega
    simp [evens, Measure.dirac_apply' _ hs, hj]
  have h := hac h0
  rw [Measure.toSignedMeasure_apply_measurable hs] at h
  simp at h

-- The L-space is not the set of signed measures that one law dominates: `δ₀ + δ₂` lies in it,
-- through a combination of the laws `δ₀` and `δ₂`, but no single law `δ_{2n}` dominates it.
example : (Measure.dirac 0 + Measure.dirac 2 : Measure ℕ).toSignedMeasure ∈ evens.lSpace ∧
    ∀ n, ¬ (Measure.dirac 0 + Measure.dirac 2 : Measure ℕ).toSignedMeasure ≪ᵥ
      (evens.law n : Measure ℕ).toENNRealVectorMeasure := by
  refine ⟨⟨fun j => if j = 0 then 0 else 1, fun j => (1 : ℝ≥0) / 2 / 2 ^ j,
    fun _ => by positivity, tsum_weights,
    VectorMeasure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩, fun n hn => ?_⟩
  · rw [Measure.toENNRealVectorMeasure_apply_measurable hs, Measure.sum_apply _ hs,
      tsum_eq_zero_iff] at h0
    have h0s : (0 : ℕ) ∉ s := by simpa [evens, Measure.dirac_apply' _ hs] using h0 0
    have h2s : (2 : ℕ) ∉ s := by simpa [evens, Measure.dirac_apply' _ hs] using h0 1
    rw [Measure.toSignedMeasure_apply_measurable hs, measureReal_def, add_apply,
      Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs, Set.indicator_of_notMem h0s,
      Set.indicator_of_notMem h2s]
    simp
  · have key : ∀ m : ℕ, m ≠ 2 * n →
        (Measure.dirac 0 + Measure.dirac 2 : Measure ℕ) {m} ≠ 0 → False := by
      intro m hm hpos
      have hs : MeasurableSet ({m} : Set ℕ) := measurableSet_singleton m
      have h0 : (evens.law n : Measure ℕ).toENNRealVectorMeasure {m} = 0 := by
        rw [Measure.toENNRealVectorMeasure_apply_measurable hs]
        simp [evens, Measure.dirac_apply' _ hs, Ne.symm hm]
      have h := hn h0
      rw [Measure.toSignedMeasure_apply_measurable hs, measureReal_def,
        ENNReal.toReal_eq_zero_iff] at h
      rcases h with h | h
      · exact hpos h
      · exact measure_ne_top _ _ h
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · exact key 2 (by norm_num) (by simp)
    · exact key 0 (by omega) (by simp)

end MathlibExtTest.Probability.Statistics.StatisticalExperiment
