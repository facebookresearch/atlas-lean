/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.HasLaw

/-!
# Uniform bounds transfer through an independent countable initial state

Draft. If `ξ` has law `μ`, is independent of a measurable countable-valued `n₀`, and `μ (S x) ≤ ε`
for every `x`, then `P {ξ ∈ S n₀} ≤ ε`. The sets `S x` need not be measurable.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IndepBound

theorem measure_mem_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Type*} [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {Y : Type*} [MeasurableSpace Y] {n₀ : Ω → X} {ξ : Ω → Y} {μ : Measure Y}
    (hn : Measurable n₀) (hξ : HasLaw ξ μ P) (hind : IndepFun n₀ ξ P) (S : X → Set Y)
    {ε : ℝ≥0∞} (hS : ∀ x, μ (S x) ≤ ε) : P {ω | ξ ω ∈ S (n₀ ω)} ≤ ε := by
  have hsub : {ω | ξ ω ∈ S (n₀ ω)} ⊆
      ⋃ x, n₀ ⁻¹' {x} ∩ ξ ⁻¹' toMeasurable μ (S x) := by
    intro ω hω
    exact mem_iUnion.2 ⟨n₀ ω, rfl, subset_toMeasurable μ (S (n₀ ω)) hω⟩
  have hξT : ∀ x, P (ξ ⁻¹' toMeasurable μ (S x)) = μ (S x) := fun x => by
    rw [← measure_toMeasurable (S x), ← hξ.map_eq,
      Measure.map_apply_of_aemeasurable hξ.aemeasurable (measurableSet_toMeasurable _ _)]
  have hterm : ∀ x, P (n₀ ⁻¹' {x} ∩ ξ ⁻¹' toMeasurable μ (S x)) ≤ P (n₀ ⁻¹' {x}) * ε :=
    fun x => by
      rw [hind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton x)
        (measurableSet_toMeasurable _ _), hξT]
      exact mul_le_mul_right (hS x) _
  have hsum : ∑' x, P (n₀ ⁻¹' {x}) = 1 := by
    rw [← measure_iUnion (fun x y hxy => ?_) (fun x => hn (measurableSet_singleton x))]
    · rw [← preimage_iUnion, iUnion_of_singleton, preimage_univ, measure_univ]
    · exact Disjoint.preimage _ (disjoint_singleton.2 hxy)
  calc P {ω | ξ ω ∈ S (n₀ ω)} ≤ P (⋃ x, n₀ ⁻¹' {x} ∩ ξ ⁻¹' toMeasurable μ (S x)) :=
        measure_mono hsub
    _ ≤ ∑' x, P (n₀ ⁻¹' {x} ∩ ξ ⁻¹' toMeasurable μ (S x)) := measure_iUnion_le _
    _ ≤ ∑' x, P (n₀ ⁻¹' {x}) * ε := tsum_le_tsum hterm
    _ = ε := by rw [ENNReal.tsum_mul_right, hsum, one_mul]

end IndepBound

end WantedExt.Biology.HamiltonJacobiLimitWanted
