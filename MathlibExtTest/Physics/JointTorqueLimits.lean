/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Physics.JointTorqueLimits
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests for joint torque limits

The examples apply `MathlibExt.Physics.joint_torque_limits_path_acceleration` to a three-joint
path with nonzero speed and curvature. They check positive and negative interval endpoints,
both zero-coefficient outcomes, and feasible acceleration membership.

## Main results

- `MathlibExtTest.Physics.JointTorqueLimits.positive_interval` checks the positive coefficient.

The examples test `MathlibExt.Physics.joint_torque_limits_path_acceleration` using the private
fixtures `MathlibExtTest.Physics.JointTorqueLimits.direction`,
`MathlibExtTest.Physics.JointTorqueLimits.curvature`,
`MathlibExtTest.Physics.JointTorqueLimits.path`,
`MathlibExtTest.Physics.JointTorqueLimits.path_hasDerivAt`,
`MathlibExtTest.Physics.JointTorqueLimits.path_deriv`,
`MathlibExtTest.Physics.JointTorqueLimits.path_deriv_hasDerivAt`.
-/

open Matrix Set

namespace MathlibExtTest.Physics.JointTorqueLimits

private def direction : Fin 3 → ℝ := ![1, -2, 0]

private def curvature : Fin 3 → ℝ := ![0, 0, 1]

private def path (t : ℝ) : Fin 3 → ℝ := t • direction + t ^ 2 • curvature

private theorem path_hasDerivAt (s : ℝ) :
    HasDerivAt path (direction + (2 * s) • curvature) s := by
  convert! ((hasDerivAt_id s).smul_const direction).add
    ((hasDerivAt_pow 2 s).smul_const curvature) using 1
  simp

private theorem path_deriv : deriv path = fun s => direction + (2 * s) • curvature := by
  funext s
  exact (path_hasDerivAt s).deriv

private theorem path_deriv_hasDerivAt (s : ℝ) :
    HasDerivAt (deriv path) ((2 : ℝ) • curvature) s := by
  rw [path_deriv]
  convert! (hasDerivAt_const s direction).add
    (((hasDerivAt_id s).const_mul 2).smul_const curvature) using 1
  simp

/-- `MathlibExtTest.Physics.JointTorqueLimits.positive_interval` checks the positive actuator's
interval endpoints on the three-joint path. -/
public theorem positive_interval : {u : ℝ | -1 ≤ u + 1 ∧ u + 1 ≤ 3} = Icc (-2) 2 := by
  have result := MathlibExt.Physics.joint_torque_limits_path_acceleration
    (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) (fun _ => ![1, 0, 1]) path 0 1
    (path_hasDerivAt 0).differentiableAt (path_deriv_hasDerivAt 0).differentiableAt
    (by norm_num) ![-1, -4, 2] ![3, 2, 4] (by intro i; fin_cases i <;> norm_num)
  simp only [(path_deriv_hasDerivAt 0).deriv] at result
  have h := (result.2.1 0).1
  convert! h (by norm_num [path_deriv, direction]) using 1
  all_goals norm_num [path_deriv, direction, curvature, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

example : {u : ℝ | -4 ≤ -2 * u ∧ -2 * u ≤ 2} = Icc (-1) 2 := by
  have result := MathlibExt.Physics.joint_torque_limits_path_acceleration
    (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) (fun _ => ![1, 0, 1]) path 0 1
    (path_hasDerivAt 0).differentiableAt (path_deriv_hasDerivAt 0).differentiableAt
    (by norm_num) ![-1, -4, 2] ![3, 2, 4] (by intro i; fin_cases i <;> norm_num)
  simp only [(path_deriv_hasDerivAt 0).deriv] at result
  have h := (result.2.1 1).2.1
  convert! h (by norm_num [path_deriv, direction]) using 1
  all_goals norm_num [path_deriv, direction, curvature, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm]

example : {u : ℝ | 2 ≤ 0 * u + 3 ∧ 0 * u + 3 ≤ 4} = univ := by
  have result := MathlibExt.Physics.joint_torque_limits_path_acceleration
    (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) (fun _ => ![1, 0, 1]) path 0 1
    (path_hasDerivAt 0).differentiableAt (path_deriv_hasDerivAt 0).differentiableAt
    (by norm_num) ![-1, -4, 2] ![3, 2, 4] (by intro i; fin_cases i <;> norm_num)
  simp only [(path_deriv_hasDerivAt 0).deriv] at result
  have h := (result.2.1 2).2.2
  convert! (h (by norm_num [path_deriv, direction])).1 (by norm_num [curvature]) using 1
  norm_num [path_deriv, direction, curvature, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

example : {u : ℝ | 2 ≤ 0 * u + 5 ∧ 0 * u + 5 ≤ 4} = ∅ := by
  have result := MathlibExt.Physics.joint_torque_limits_path_acceleration
    (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) (fun _ => ![1, 0, 3]) path 0 1
    (path_hasDerivAt 0).differentiableAt (path_deriv_hasDerivAt 0).differentiableAt
    (by norm_num) ![-1, -4, 2] ![3, 2, 4] (by intro i; fin_cases i <;> norm_num)
  simp only [(path_deriv_hasDerivAt 0).deriv] at result
  have h := (result.2.1 2).2.2
  convert! (h (by norm_num [path_deriv, direction])).2 (by norm_num [curvature]) using 1
  norm_num [path_deriv, direction, curvature, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

example (u : ℝ) :
    (∀ i : Fin 3, ![-1, -4, 2] i ≤
      (u • direction + (2 : ℝ) • curvature + ![1, 0, 1] : Fin 3 → ℝ) i ∧
      (u • direction + (2 : ℝ) • curvature + ![1, 0, 1] : Fin 3 → ℝ) i ≤ ![3, 2, 4] i) ↔
      u ∈ Icc (-1) 2 := by
  have result := MathlibExt.Physics.joint_torque_limits_path_acceleration
    (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) (fun _ => ![1, 0, 1]) path 0 1
    (path_hasDerivAt 0).differentiableAt (path_deriv_hasDerivAt 0).differentiableAt
    (by norm_num) ![-1, -4, 2] ![3, 2, 4] (by intro i; fin_cases i <;> norm_num)
  simp only [(path_deriv_hasDerivAt 0).deriv] at result
  have membership := result.2.2.2 u
  simp only [path_deriv, mul_zero, zero_smul, add_zero, one_pow, one_smul,
    one_mulVec, mem_ofPred_eq] at membership
  constructor
  · intro hu
    have h := membership.mp hu
    have h0 := h 0
    have h1 := h 1
    norm_num [direction, curvature, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 h1
    constructor <;> linarith
  · intro hu
    apply membership.mpr
    intro i
    fin_cases i <;>
      norm_num [direction, curvature, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    all_goals rcases hu with ⟨hl, hr⟩; constructor <;> linarith

example :
    {u : ℝ | ∀ i : Fin 3, ![-1, -4, 2] i ≤
      (u • direction + (2 : ℝ) • curvature + ![1, 0, 3] : Fin 3 → ℝ) i ∧
      (u • direction + (2 : ℝ) • curvature + ![1, 0, 3] : Fin 3 → ℝ) i ≤ ![3, 2, 4] i} = ∅ := by
  have result := MathlibExt.Physics.joint_torque_limits_path_acceleration
    (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) (fun _ => ![1, 0, 3]) path 0 1
    (path_hasDerivAt 0).differentiableAt (path_deriv_hasDerivAt 0).differentiableAt
    (by norm_num) ![-1, -4, 2] ![3, 2, 4] (by intro i; fin_cases i <;> norm_num)
  simp only [(path_deriv_hasDerivAt 0).deriv] at result
  have intersection := result.2.2.1
  have empty := ((result.2.1 2).2.2 (by norm_num [path_deriv, direction])).2
    (by norm_num [curvature])
  simp only [path_deriv, mul_zero, zero_smul, add_zero, one_pow, one_smul,
    one_mulVec] at intersection empty
  rw [intersection]
  exact iInter_eq_empty_of_eq_empty empty

end MathlibExtTest.Physics.JointTorqueLimits
