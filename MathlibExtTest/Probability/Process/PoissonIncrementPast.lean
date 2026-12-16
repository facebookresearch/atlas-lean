/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Process.PoissonIncrementPast

/-! # Tests of Poisson increment independence -/

open MeasureTheory ProbabilityTheory
open scoped NNReal
open MathlibExt.Probability.BlumenthalZeroOne (naturalFiltration measurable_naturalFiltration)

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {N : ℝ≥0 → Ω → ℕ} {r s t : ℝ≥0}

-- The past can include observations at both the start of the interval and an earlier time.
example (hN : IsPoissonProcess N r P) (hr : 0 < r) (hm : ∀ u, Measurable (N u))
    (hst : s ≤ t) (u : ℝ≥0) (hu : u ≤ s) (a b : ℝ) :
    let D := fun ω ↦ (N t ω : ℝ) - N s ω
    let A := {ω | a ≤ (N u ω : ℝ)} ∩ {ω | (N s ω : ℝ) ≤ b}
    P (D ⁻¹' Set.Ioi 0 ∩ A) = P (D ⁻¹' Set.Ioi 0) * P A := by
  intro D A
  have hmR (v) : Measurable (fun ω ↦ (N v ω : ℝ)) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (hm v)
  have h := (hN.indep_future_increment_natural_past hr hm hst).1
  apply (Indep_iff _ _ _).mp h
  · exact ⟨_, measurableSet_Ioi, rfl⟩
  · exact ((measurable_naturalFiltration hmR hu) measurableSet_Ici).inter
      ((measurable_naturalFiltration hmR (le_refl s)) measurableSet_Iic)

-- A zero-length interval is allowed at any observation time.
example (hN : IsPoissonProcess N r P) (hr : 0 < r) (hm : ∀ u, Measurable (N u)) :
    Indep (MeasurableSpace.comap (fun _ : Ω ↦ (0 : ℝ)) inferInstance)
      (naturalFiltration (fun u ω ↦ (N u ω : ℝ))
        (fun u ↦ (measurable_of_countable _).comp (hm u)) s) P := by
  simpa only [sub_self] using (hN.indep_future_increment_natural_past hr hm (le_refl s)).1
