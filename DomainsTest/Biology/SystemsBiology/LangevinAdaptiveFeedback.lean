/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.LangevinAdaptiveFeedback
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

open MeasureTheory Domains.Biology.LangevinAdaptiveFeedback

private noncomputable def linearResponse (b target : ℝ) : Model where
  ωa := ⟨10, by norm_num⟩
  ωm := ⟨1, by norm_num⟩
  slower := by norm_num
  Δa := ⟨2, by norm_num⟩
  Δm := ⟨3, by norm_num⟩
  a₀ := target
  β := b
  s := 2
  G := fun s m ↦ m - s
  differentiable := differentiable_snd.sub differentiable_fst
  smoothControl := contDiff_id.sub contDiff_const
  control_pos := by intro m; simp
  stimulus_neg := by intro m; simp

-- The adapted control is 3 at target 1. The fixed point persists even for negative β.
example : (linearResponse (-2) 1).drift (1, 3) = (0, 0) := by
  apply ((linearResponse (-2) 1).adapted_iff 3).mpr
  norm_num [linearResponse]

-- With half feedback, the C term reverses the sign of the control drift.
example : (linearResponse (1 / 2) 1).drift (2, 3) = (-10, 7) := by
  norm_num [Model.drift, linearResponse, Prod.ext_iff]

-- Both derivatives of the nonconstant density matter, with unequal diffusivities.
example : (linearResponse (1 / 2) 1).current (fun x ↦ x.1 + 2 * x.2) (2, 3) 0 = -82 ∧
    (linearResponse (1 / 2) 1).current (fun x ↦ x.1 + 2 * x.2) (2, 3) 1 = 50 := by
  norm_num [Model.current, Model.drift, linearResponse, deriv_const_add,
    deriv_const_mul_field, deriv_add_const]

-- The true flux is not assumed zero in a stationary state. For a zero target the relative
-- observable is instead genuinely undefined, independent of what the stationary mean is.
example {U : Set (ℝ × ℝ)} (q : (linearResponse 1 0).StationaryDensity U) :
    q.relativeError = none := by simp [Model.StationaryDensity.relativeError, linearResponse]

-- The exponential slope in this example is 2, not its reciprocal.
example : (2 : ℝ) / 10 / 3 = (2 / 10 / 2) * Real.log (1 / Real.exp (-(2 / 3 : ℝ))) := by
  convert (linearResponse 1 1).leadingOrder_energySpeedAccuracy
    (ε₀ := 1) (κ := 2) (by norm_num) (by norm_num) using 1 <;> norm_num [linearResponse]
