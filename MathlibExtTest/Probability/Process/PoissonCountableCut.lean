/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.PoissonCountableCut

open MeasureTheory Set ProbabilityTheory
open scoped NNReal ENNReal

namespace ProbabilityTheory.Test

private noncomputable def chooseCut {Ω : Type*} (B : Set Ω) (s u : ℝ≥0) : Ω → ℝ≥0 := by
  classical
  exact fun ω ↦ if ω ∈ B then s else u

-- A past event at the earlier time can select whether to stop there or at the later time.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hN : IsPoissonProcess N r P) (hr : 0 < r)
    (hm : ∀ t, Measurable (N t)) (hR : ∀ᵐ ω ∂P, IsRightContinuous (fun t ↦ N t ω))
    {s u : ℝ≥0} (hsu : s ≤ u) {B : Set Ω}
    (hB : MeasurableSet[IsPoissonProcess.observedPast hm s] B) :
    let τ := chooseCut B s u
    P (B ∩ (fun ω ↦ N (τ ω + 1) ω - N (τ ω) ω) ⁻¹' {0}) = P B * poissonMeasure r {0} := by
  classical
  intro τ
  let F := IsPoissonProcess.observedPast hm
  have hBs {v : ℝ≥0} (hsv : s ≤ v) : MeasurableSet[F v] B := (F.mono hsv) _ hB
  have hStop (v : ℝ≥0) : MeasurableSet[F v] {ω | τ ω ≤ v} := by
    by_cases hsv : s ≤ v
    · by_cases huv : u ≤ v
      · have he : {ω | τ ω ≤ v} = univ := by
          ext ω
          by_cases h : ω ∈ B <;> simp [τ, chooseCut, *]
        rw [he]
        exact @MeasurableSet.univ Ω (F v)
      · have he : {ω | τ ω ≤ v} = B := by
          ext ω
          by_cases h : ω ∈ B <;> simp [τ, chooseCut, *]
        rw [he]
        exact hBs hsv
    · have huv : ¬ u ≤ v := fun h ↦ hsv (hsu.trans h)
      have he : {ω | τ ω ≤ v} = ∅ := by
        ext ω
        by_cases h : ω ∈ B <;> simp [τ, chooseCut, *]
      rw [he]
      exact @MeasurableSet.empty Ω (F v)
  have hStopB (v : ℝ≥0) : MeasurableSet[F v] (B ∩ {ω | τ ω ≤ v}) := by
    by_cases hsv : s ≤ v
    · exact (hBs hsv).inter (hStop v)
    · have he : B ∩ {ω | τ ω ≤ v} = ∅ := by
        ext ω
        by_cases h : ω ∈ B <;> simp [τ, chooseCut, *]
      rw [he]
      exact @MeasurableSet.empty Ω (F v)
  have hBm : MeasurableSet B := F.le s _ hB
  simpa only [mul_one] using hN.measure_inter_increment_at_stopping_cut hr hm hR τ 1
    hStop hBm hStopB (measurableSet_singleton 0)

end ProbabilityTheory.Test
