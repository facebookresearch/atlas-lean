/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.Ergodic.SemiflowInvariantMeasures
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Tests for time-average measures (the normalization on a constant curve and on the identity
curve, and the zero measure on an empty window), for the vanishing integral of the coboundary of
the indicator of `true` under `not` on `Bool`, which takes the values `-1` and `1`, and for the
Krylov–Bogolyubov theorem for the identity semiflow on `ℝ`. -/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace MathlibExtTest.Dynamics.Ergodic.SemiflowInvariantMeasures

open MathlibExt.Dynamics.Ergodic

/-- A constant curve has the Dirac mass as its time-average measure. -/
example (x : ℝ) : timeAverageMeasure (fun _ : ℝ => x) 0 2 = Measure.dirac x := by
  ext s hs
  rw [timeAverageMeasure_apply measurable_const hs, Measure.dirac_apply' x hs]
  by_cases hx : x ∈ s
  · simp [hx, Real.volume_Ioc, ENNReal.inv_mul_cancel]
  · simp [hx]

/-- The time-average measure is a probability measure on a window of positive length. -/
example : IsProbabilityMeasure (timeAverageMeasure (id : ℝ → ℝ) 0 2) :=
  isProbabilityMeasure_timeAverageMeasure measurable_id (by norm_num)

/-- On the window `(0, 2]` the identity curve has mean `1`. -/
example : ∫ x, x ∂(timeAverageMeasure (id : ℝ → ℝ) 0 2) = 1 := by
  rw [integral_timeAverageMeasure measurable_id (by norm_num)
    (g := fun x : ℝ => x) stronglyMeasurable_id]
  simp only [id, integral_id]
  norm_num

/-- An empty window gives the zero measure. -/
example (γ : ℝ → ℝ) : timeAverageMeasure γ 1 0 = 0 := by
  simp [timeAverageMeasure]

/-- The fair mixture of the two Dirac masses on `Bool`. -/
noncomputable def half : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure half :=
  ⟨by simp [half, ENNReal.inv_two_add_inv_two]⟩

/-- `not` preserves the fair mixture. -/
theorem measurePreserving_not : MeasurePreserving not half half := by
  refine ⟨measurable_of_finite _, ?_⟩
  unfold half
  rw [Measure.map_smul, Measure.map_add _ _ (measurable_of_finite not),
    Measure.map_dirac' (measurable_of_finite not), Measure.map_dirac' (measurable_of_finite not)]
  · simp [add_comm]
  · exact (measurable_of_finite not).aemeasurable

/-- The indicator of `true`. -/
def ind (b : Bool) : ℝ := if b then 1 else 0

/-- Its coboundary under `not` is `-1` at `true` and `1` at `false`. -/
example : ind (!true) - ind true = -1 ∧ ind (!false) - ind false = 1 := by
  norm_num [ind]

/-- The coboundary has integral zero for the fair mixture. -/
example : ∫ b, (ind (!b) - ind b) ∂half = 0 :=
  integral_coboundary_eq_zero measurePreserving_not (measurable_of_finite _)
    (Integrable.of_finite)

/-- The identity semiflow on `ℝ` has an invariant probability measure carried by `[0, 1]`. -/
example : ∃ μ ∈ invariantProbabilityMeasures (Flow.id ℝ≥0 ℝ), μ (Icc 0 1) = 1 :=
  exists_mem_invariantProbabilityMeasures_of_mapsTo (Flow.id ℝ≥0 ℝ) isCompact_Icc
    ⟨0, by norm_num⟩ fun _ => mapsTo_id _

end MathlibExtTest.Dynamics.Ergodic.SemiflowInvariantMeasures
