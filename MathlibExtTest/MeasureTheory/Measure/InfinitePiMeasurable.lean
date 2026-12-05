/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Measure.InfinitePiMeasurable

/-! Tests for measurable families of infinite product measures: Dirac factors moving with the
parameter, and a family that switches between two product laws. -/

open MeasureTheory

namespace MathlibExtTest.MeasureTheory.Measure.InfinitePiMeasurable

/-- Products of Dirac masses at a moving point. -/
example : Measurable fun a : ℝ ↦ Measure.infinitePi fun _ : ℕ ↦ Measure.dirac a :=
  Measure.measurable_infinitePi fun _ ↦ Measure.measurable_dirac

/-- A family whose factors switch from `δ₀` to `δ₁` on a measurable set of parameters. -/
example : Measurable fun a : ℝ ↦
    Measure.infinitePi fun n : ℕ ↦ if a ≤ n then Measure.dirac (0 : ℝ) else Measure.dirac 1 := by
  refine Measure.measurable_infinitePi fun n ↦ ?_
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
    measurable_const

end MathlibExtTest.MeasureTheory.Measure.InfinitePiMeasurable
