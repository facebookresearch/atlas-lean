/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Physics.Mechanics.TwoInertiaFlexibleShaftModel
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Tests for the two-inertia flexible-shaft model as data

With inertias `2` and `3`, stiffness `5` and damping `7`: the shaft torque at twist `1` and relative
speed `2` is `19`, the matrices have the expected signed entries, the model is damped, and the
model with damping `0` is undamped. The state at rest with zero inputs is a trajectory, while a
constant motor torque `1` with the rotors at rest is not.
-/

public section

namespace DomainsTest.Physics.Mechanics.TwoInertiaFlexibleShaftModel

open Set Domains.Physics.Mechanics

/-- Inertias `2` and `3`, stiffness `5`, damping `7`. -/
noncomputable def damped : TwoInertiaFlexibleShaft :=
  ⟨2, 3, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The same model with damping `0`. -/
noncomputable def undamped : TwoInertiaFlexibleShaft :=
  ⟨2, 3, 5, 0, by norm_num, by norm_num, by norm_num, le_rfl⟩

example : damped.shaftTorque 1 2 0 0 = 19 := by
  norm_num [TwoInertiaFlexibleShaft.shaftTorque, damped]

example : damped.shaftTorque 0 0 1 2 = -19 := by
  norm_num [TwoInertiaFlexibleShaft.shaftTorque, damped]

example : damped.stateMatrix 1 0 = -5 / 2 ∧ damped.stateMatrix 3 1 = 7 / 3 := by
  norm_num [TwoInertiaFlexibleShaft.stateMatrix, damped]

example : damped.inputMatrix 1 0 = 1 / 2 ∧ damped.inputMatrix 3 1 = -1 / 3 := by
  norm_num [TwoInertiaFlexibleShaft.inputMatrix, damped]

example : ¬ damped.IsUndamped ∧ undamped.IsUndamped := by
  norm_num [TwoInertiaFlexibleShaft.IsUndamped, damped, undamped]

/-- At rest with zero inputs and no breakpoints, the model is on a trajectory. -/
example : damped.IsTrajectory 0 0 ∅ 0 0 0 0 where
  breakpoints_finite _ _ := by simp
  continuousOn_Tm := continuousOn_const
  continuousOn_TL := continuousOn_const
  right_limit_Tm _ ht := by simp at ht
  right_limit_TL _ ht := by simp at ht
  left_limit_Tm _ ht := by simp at ht
  left_limit_TL _ ht := by simp at ht
  contDiffOn_θm := contDiffOn_const (c := (0 : ℝ))
  contDiffOn_θl := contDiffOn_const (c := (0 : ℝ))
  continuousOn_ωm := continuousOn_const
  continuousOn_ωl := continuousOn_const
  differentiable_ωm _ _ := differentiableWithinAt_const _
  differentiable_ωl _ _ := differentiableWithinAt_const _
  ωm_eq _ _ := by simp
  ωl_eq _ _ := by simp
  motor_balance _ _ := by simp [TwoInertiaFlexibleShaft.shaftTorque]
  load_balance _ _ := by simp [TwoInertiaFlexibleShaft.shaftTorque]

/-- A constant motor torque `1` cannot hold both rotors at rest. -/
example : ¬ damped.IsTrajectory 1 0 ∅ 0 0 0 0 := by
  intro h
  have := h.motor_balance 0 (by simp)
  simp [TwoInertiaFlexibleShaft.shaftTorque] at this

end DomainsTest.Physics.Mechanics.TwoInertiaFlexibleShaftModel
