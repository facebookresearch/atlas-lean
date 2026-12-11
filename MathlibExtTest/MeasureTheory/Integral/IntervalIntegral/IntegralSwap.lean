/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.IntervalIntegral.IntegralSwap
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Tests for swapping an interval integral with the integral against a finite measure

* For the point mass at `1` and `g u τ = u τ`, both sides over `[0, 2]` are `∫ τ in 0..2, τ = 2`.
* The orientation of the interval is free: over `[2, 0]` both sides are `-2`.
-/

open MeasureTheory Set

namespace MathlibExtTest.MeasureTheory.Integral.IntervalIntegral.IntegralSwap

-- `g u τ = u τ` is jointly continuous.
private theorem continuous_mul : Continuous (Function.uncurry fun u τ : ℝ => u * τ) :=
  continuous_fst.mul continuous_snd

-- The point mass at `1` vanishes off the compact `{1}`.
private theorem dirac_one_compl : Measure.dirac (1 : ℝ) ({1} : Set ℝ)ᶜ = 0 := by
  simp

/-- Over `[0, 2]`. -/
example : ∫ u, (∫ τ in (0 : ℝ)..2, u * τ) ∂Measure.dirac (1 : ℝ) =
    ∫ τ in (0 : ℝ)..2, ∫ u, u * τ ∂Measure.dirac (1 : ℝ) :=
  integral_intervalIntegral_swap_of_continuous isCompact_singleton dirac_one_compl continuous_mul
    0 2

/-- Over `[2, 0]`. -/
example : ∫ u, (∫ τ in (2 : ℝ)..0, u * τ) ∂Measure.dirac (1 : ℝ) =
    ∫ τ in (2 : ℝ)..0, ∫ u, u * τ ∂Measure.dirac (1 : ℝ) :=
  integral_intervalIntegral_swap_of_continuous isCompact_singleton dirac_one_compl continuous_mul
    2 0

end MathlibExtTest.MeasureTheory.Integral.IntervalIntegral.IntegralSwap
