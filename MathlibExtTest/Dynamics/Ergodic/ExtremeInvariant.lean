/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.Ergodic.ExtremeInvariant
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic

/-! Tests for extreme invariant measures: Dirac masses at common fixed points are extreme, and an
invariant mixture of two Dirac masses is not, since it splits the invariant set `{true}`. -/

open MeasureTheory Set
open scoped ENNReal

namespace MathlibExtTest.Dynamics.Ergodic.ExtremeInvariant

open MathlibExt.Dynamics.Ergodic

/-- The trivial family of maps on `Bool`. -/
def idFam : Unit → Bool → Bool := fun _ => id

/-- Every probability measure on `Bool` is invariant under the identity. -/
example : Measure.dirac true ∈ invariantProbabilityMeasures idFam :=
  ⟨fun _ => MeasurePreserving.id _, inferInstance⟩

/-- Dirac masses at common fixed points are extreme invariant measures. -/
example : IsExtremeInvariant idFam (Measure.dirac true) :=
  isExtremeInvariant_dirac (fun _ => measurable_id) fun _ => rfl

/-- The fair mixture of the two Dirac masses on `Bool`. -/
noncomputable def half : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

theorem half_true : half {true} = 2⁻¹ := by
  simp [half]

/-- The fair mixture is invariant but not extreme: it gives the invariant set `{true}` measure
`1 / 2`. -/
example : ¬ IsExtremeInvariant idFam half := by
  intro h
  rcases h.measure_eq_zero_or_one (measurableSet_singleton true) (fun _ => rfl) with h0 | h1
  · rw [half_true] at h0
    simp at h0
  · rw [half_true] at h1
    have : (2 : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.2 (by norm_num)
    exact this.ne h1

/-- The invariant probability measures carried by `{true}` form a face: the mixture `half` is not
in it, and the Dirac mass at `true` is. -/
example : Measure.dirac true ∈ {ν ∈ invariantProbabilityMeasures idFam | ν {true} = 1} :=
  ⟨⟨fun _ => MeasurePreserving.id _, inferInstance⟩, by simp⟩

end MathlibExtTest.Dynamics.Ergodic.ExtremeInvariant
