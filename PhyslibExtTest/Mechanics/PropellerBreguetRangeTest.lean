/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Mechanics.PropellerBreguetRange
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Propeller cruise range checks

A cruise with `V = 2`, `Λ = 2`, `η = 1 / 2` and `c = 1 / 4` burns half its initial weight in
`2 * log 2` units of time. Check the drag, power balance, burn law, and air-path distance
on an explicit trajectory independently, and then apply the theorem to that trajectory.
-/

namespace PhyslibExtTest.Mechanics.PropellerBreguetRange

private noncomputable def weight (t : ℝ) : ℝ := 2 * Real.exp (-(1 / 2) * t)
private noncomputable def drag (t : ℝ) : ℝ := Real.exp (-(1 / 2) * t)
private noncomputable def shaftPower (t : ℝ) : ℝ := 4 * Real.exp (-(1 / 2) * t)
private noncomputable def airPath (t : ℝ) : ℝ := 2 * t + 7
private noncomputable def duration : ℝ := 2 * Real.log 2

private theorem weight_start : weight 0 = 2 := by simp [weight]

private theorem weight_finish : weight duration = 1 := by
  have harg : -(1 / 2 : ℝ) * duration = -Real.log 2 := by unfold duration; ring
  rw [weight, harg, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

private theorem drag_eq (t : ℝ) : drag t = weight t / 2 := by
  unfold drag weight
  ring

private theorem power_balance (t : ℝ) : (1 / 2) * shaftPower t = drag t * 2 := by
  unfold shaftPower drag
  ring

private theorem fuel_burn (t : ℝ) : HasDerivAt weight (-(1 / 4) * shaftPower t) t := by
  have harg : HasDerivAt (fun x : ℝ => -(1 / 2) * x) (-(1 / 2)) t := by
    simpa using (hasDerivAt_id t).const_mul (-(1 / 2) : ℝ)
  have hrate : 2 * (Real.exp (-(1 / 2) * t) * (-(1 / 2))) = -(1 / 4) * shaftPower t := by
    unfold shaftPower
    ring
  rw [← hrate]
  exact harg.exp.const_mul 2

private theorem air_speed (t : ℝ) : HasDerivAt airPath 2 t := by
  unfold airPath
  simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul (2 : ℝ)).add_const 7

-- Compute the distance directly from the path and independently compare with the range formula.
example : airPath duration - airPath 0 = 4 * Real.log 2 ∧
    airPath duration - airPath 0 =
      (1 / 2) / (1 / 4) * 2 * Real.log (weight 0 / weight duration) := by
  have hdistance : airPath duration - airPath 0 = 4 * Real.log 2 := by
    unfold airPath duration
    ring
  refine ⟨hdistance, ?_⟩
  rw [hdistance, weight_start, weight_finish]
  norm_num

-- Instantiate the public theorem with the independently verified cruise data.
example : airPath duration - airPath 0 = 4 * Real.log 2 := by
  have hT : 0 ≤ duration := mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  have hWend : weight duration ∈ Set.Ioo 0 (weight 0) := by
    rw [weight_finish, weight_start, Set.mem_Ioo]
    norm_num
  have hWpos (t : ℝ) : 0 < weight t := mul_pos (by norm_num) (Real.exp_pos _)
  have hrange := AircraftPerformance.propeller_cruise_range_eq
    (V := 2) (Λ := 2) (η := 1 / 2) (c := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num [Set.mem_Ioc]) (by norm_num) hT hWend
    (fun t _ => hWpos t) (fun t _ => drag_eq t) (fun t _ => power_balance t)
    (fun t _ => fuel_burn t) (fun t _ => air_speed t)
  rw [weight_start, weight_finish] at hrange
  norm_num at hrange
  exact hrange

end PhyslibExtTest.Mechanics.PropellerBreguetRange
