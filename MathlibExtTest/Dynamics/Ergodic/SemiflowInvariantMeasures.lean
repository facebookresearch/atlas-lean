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

/-! Tests for time-average measures: the normalization on a constant curve and on the identity
curve, the zero measure on an empty window, and the vanishing integral of a coboundary of the
identity map. -/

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

/-- The coboundary of any measurable function under the identity has integral zero. -/
example (μ : Measure ℝ) [IsFiniteMeasure μ] (φ : ℝ → ℝ) (hφ : Measurable φ) :
    ∫ x, (φ (id x) - φ x) ∂μ = 0 :=
  integral_comp_sub_eq_zero (MeasurePreserving.id μ) hφ (by simp)

/-- The identity semiflow on `ℝ` has an invariant probability measure carried by `[0, 1]`. -/
example : ∃ μ ∈ invariantProbabilityMeasures (Flow.id ℝ≥0 ℝ), μ (Icc 0 1) = 1 :=
  exists_mem_invariantProbabilityMeasures_of_mapsTo (Flow.id ℝ≥0 ℝ) isCompact_Icc
    ⟨0, by norm_num⟩ fun _ => mapsTo_id _

end MathlibExtTest.Dynamics.Ergodic.SemiflowInvariantMeasures
