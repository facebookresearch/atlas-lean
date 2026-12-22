/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.StationaryIncrements
import Mathlib.MeasureTheory.Measure.Dirac.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

-- Identical laws need not be identical variables: on two fair atoms the variables can swap.
example {P : Measure Bool} [IsProbabilityMeasure P] (flip : MeasurePreserving Bool.not P P)
    (v : Bool → ℝ) (hv : Measurable v) (hi : Integrable (fun b => v (!b) - v b) P) :
    ∫ b, (v (!b) - v b) ∂P = 0 := by
  have hid : MeasurePreserving id P P := MeasurePreserving.id P
  exact ((flip.hasLaw.identDistrib hid.hasLaw).comp hv).integral_sub_eq_zero hi

-- Two different strictly negative means remain strictly negative on the whole segment.
example {μ : Measure ℝ} (hμ : μ ∈ convexHull ℝ≥0
    ({Measure.dirac (-1), Measure.dirac (-3)} : Set (Measure ℝ))) : (∫ x, x ∂μ) < 0 := by
  apply (integrable_integral_neg_of_mem_convexHull (f := id) _ hμ).2
  intro ν hν
  rcases hν with rfl | hν
  · simp [integrable_dirac, integral_dirac]
  · obtain rfl : ν = Measure.dirac (-3) := hν
    simp [integrable_dirac, integral_dirac]
