/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.PoissonStoppingLine

open MeasureTheory Filter Set
open scoped NNReal ENNReal MeasureTheory

namespace ProbabilityTheory.PoissonStoppingLine.Test

private noncomputable def chooseCut {Ω : Type*} (B : Set Ω) (s t : Fin 2 → ℝ≥0) :
    Ω → Fin 2 → ℝ≥0 := by
  classical
  exact fun ω ↦ if ω ∈ B then s else t

-- The single observed event selects a vector, whose components may use different cut times.
-- The conclusion concerns every measurable event of the full joint future array.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Fin 2 → ℝ≥0 → Ω → ℕ} (hN : ∀ i, IsPoissonProcess (N i) 1 P)
    (hm : ∀ i t, Measurable (N i t)) (hi : iIndepFun (fun i ω t ↦ N i t ω) P)
    (hR : ∀ᵐ ω ∂P, ∀ i, IsRightContinuous (fun t ↦ N i t ω))
    {s t : Fin 2 → ℝ≥0} (hst : s ≤ t) {B : Set Ω}
    (hB : MeasurableSet[rectanglePast N s] B) {A : Set (Fin 2 → ℝ≥0 → ℕ)}
    (hA : MeasurableSet A) :
    P (B ∩ (fun ω ↦ future N (chooseCut B s t ω) ω) ⁻¹' A) = P B * driversLaw P N A := by
  classical
  let τ := chooseCut B s t
  have hBm : MeasurableSet B := (MeasurableSpace.le_def.mp (rectanglePast_le hm s)) _ hB
  have hAt {u : Fin 2 → ℝ≥0} (hsu : s ≤ u) : MeasurableSet[rectanglePast N u] B :=
    (MeasurableSpace.le_def.mp (rectanglePast_mono N hsu)) _ hB
  have hs (u : Fin 2 → ℝ≥0) : MeasurableSet[rectanglePast N u] {ω | τ ω ≤ u} := by
    by_cases hsu : s ≤ u
    · by_cases htu : t ≤ u
      · have he : {ω | τ ω ≤ u} = univ := by
          ext ω
          by_cases hω : ω ∈ B <;> simp [τ, chooseCut, *]
        rw [he]
        exact @MeasurableSet.univ Ω (rectanglePast N u)
      · have he : {ω | τ ω ≤ u} = B := by
          ext ω
          by_cases hω : ω ∈ B <;> simp [τ, chooseCut, *]
        rw [he]
        exact hAt hsu
    · have htu : ¬ t ≤ u := fun h ↦ hsu (hst.trans h)
      have he : {ω | τ ω ≤ u} = ∅ := by
        ext ω
        by_cases hω : ω ∈ B <;> simp [τ, chooseCut, *]
      rw [he]
      exact @MeasurableSet.empty Ω (rectanglePast N u)
  have hstopB (u : Fin 2 → ℝ≥0) : MeasurableSet[rectanglePast N u] (B ∩ {ω | τ ω ≤ u}) := by
    by_cases hsu : s ≤ u
    · exact (hAt hsu).inter (hs u)
    · have he : B ∩ {ω | τ ω ≤ u} = ∅ := by
        ext ω
        by_cases hω : ω ∈ B <;> simp [τ, chooseCut, *]
      rw [he]
      exact @MeasurableSet.empty Ω (rectanglePast N u)
  exact (future_aemeasurable_and_factor_at_stopping_line hN hm hi hR τ hs hBm hstopB).2 A hA

end ProbabilityTheory.PoissonStoppingLine.Test
