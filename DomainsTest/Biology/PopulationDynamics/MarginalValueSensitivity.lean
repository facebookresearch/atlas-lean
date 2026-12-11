/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.MarginalValueSensitivity
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for optimal residence-time sensitivity -/

open OptimalForaging Filter Topology

private noncomputable def moving : Habitat Unit where
  weight _ := 1
  weight_pos _ := zero_lt_one
  normalized := by simp
  gain _ z := (1 + z.2) * (2 + z.1) - (z.2 - (1 + 2 * z.1)) ^ 2
  travel _ _ := 1
  stay x _ := 1 + 2 * x

private theorem moving_rate (x : ℝ) (t : Unit → ℝ) :
    moving.rate x t = ((1 + t ()) * (2 + x) - (t () - (1 + 2 * x)) ^ 2) / (1 + t ()) := by
  simp [Habitat.rate, Domains.Biology.Ecology.MarginalValue.intakeRate, Habitat.meanTravel, moving]

private theorem moving_optimal {x : ℝ} (hx : 0 < 1 + 2 * x) :
    moving.IsOptimal x (moving.stay x) := by
  refine ⟨fun _ => hx.le, fun t ht => ?_⟩
  rw [moving_rate, moving_rate]
  change _ ≤ ((1 + (1 + 2 * x)) * (2 + x) - ((1 + 2 * x) - (1 + 2 * x)) ^ 2) / _
  rw [sub_self, zero_pow (by decide : 2 ≠ 0), sub_zero,
    mul_div_cancel_left₀ _ (by linarith : 1 + (1 + 2 * x) ≠ 0)]
  apply (div_le_iff₀ (by linarith [ht ()] : 0 < 1 + t ())).2
  nlinarith [sq_nonneg (t () - (1 + 2 * x))]

private theorem moving_regular : moving.RegularAt 0 := by
  constructor
  · filter_upwards [Ioi_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0)] with x hx
    refine ⟨moving_optimal (by linarith [Set.mem_Ioi.mp hx]), fun _ => zero_lt_one, fun _ => ?_⟩
    dsimp [moving]; fun_prop
  · norm_num [Habitat.meanGain, moving]
  · intro j; dsimp [moving]; fun_prop
  · intro j; exact differentiableAt_const _

-- At the optimum the gain derivative is 2, not zero (the rate derivative in time is zero).
example : moving.slope () (0, 1) = 2 := by
  have h := moving.slope_eq_rate (moving_optimal (x := 0) (by norm_num))
    (by norm_num [Habitat.meanTravel, moving]) () (by norm_num [moving])
    (by dsimp [moving]; fun_prop)
  simpa [moving_rate, moving] using h

-- The optimized fitness and the moving residence time have distinct responses.
private theorem moving_fitness_response : deriv moving.fitness 0 = 1 := by
  rw [Habitat.fitness_deriv moving_regular]
  have hf : (fun y => moving.meanGain y (moving.stay 0)) = fun y =>
      (1 + (1 : ℝ)) * (2 + y) - (1 - (1 + 2 * y)) ^ 2 := by
    funext y; simp [moving, Habitat.meanGain]
  have ht : moving.meanTravel = fun _ => 1 := by funext y; simp [Habitat.meanTravel, moving]
  have d := (((hasDerivAt_id' (0 : ℝ)).const_add 2).const_mul (1 + 1 : ℝ)).sub
    ((((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_add 1).const_sub 1 |>.fun_pow 2)
  rw [hf, ht, deriv_const, d.deriv]
  norm_num [Habitat.cycle, Habitat.meanTravel, moving]

private theorem moving_slope (z : ℝ × ℝ) : moving.slope () z = 4 + 5 * z.1 - 2 * z.2 := by
  have hd := (((hasDerivAt_id' z.2).const_add 1).mul_const (2 + z.1)).sub
    (((hasDerivAt_id' z.2).sub_const (1 + 2 * z.1)).fun_pow 2)
  calc
    moving.slope () z = _ := hd.deriv
    _ = _ := by ring

-- Mixed partial 5, fitness response 1, curvature -2: the absolute response is (1 - 5)/(-2).
example : deriv (fun y => moving.stay y ()) 0 = 2 := by
  have hs : DifferentiableAt ℝ (moving.slope ()) (0, moving.stay 0 ()) := by
    rw [funext moving_slope]; fun_prop
  have curv : deriv (fun t => moving.slope () (0, t)) (moving.stay 0 ()) = -2 := by
    simp only [moving_slope, mul_zero, add_zero]
    simpa using (((hasDerivAt_id' (moving.stay 0 ())).const_mul 2).const_sub 4).deriv
  have mixed : deriv (fun y => moving.slope () (y, moving.stay 0 ())) 0 = 5 := by
    simp only [moving_slope]
    simpa using ((((hasDerivAt_id' (0 : ℝ)).const_mul 5).const_add 4).sub_const
      (2 * moving.stay 0 ())).deriv
  rw [Habitat.residence_deriv moving_regular (by norm_num [moving]) hs (by rw [curv]; norm_num),
    curv, mixed, moving_fitness_response]
  norm_num

private noncomputable def skipped : Habitat Bool where
  weight _ := 1 / 2
  weight_pos _ := by norm_num
  normalized := by norm_num
  gain k z := if k then (2 + z.2) * 2 - (z.2 - 1) ^ 2 else 0
  travel _ _ := 1
  stay _ k := if k then 1 else 0

private theorem skipped_rate (t : Bool → ℝ) :
    skipped.rate 0 t = ((1 / 2) * ((2 + t true) * 2 - (t true - 1) ^ 2)) /
      (1 + ((1 / 2) * t true + (1 / 2) * t false)) := by
  norm_num [Habitat.rate, Domains.Biology.Ecology.MarginalValue.intakeRate, Habitat.meanTravel,
    skipped, add_comm]

private theorem skipped_optimal : skipped.IsOptimal 0 (skipped.stay 0) := by
  refine ⟨fun k => by cases k <;> norm_num [skipped], fun t ht => ?_⟩
  rw [skipped_rate, skipped_rate]
  change _ ≤ (1 / 2 * ((2 + 1) * 2 - (1 - 1) ^ 2)) / (1 + (1 / 2 * 1 + 1 / 2 * 0))
  norm_num
  apply (div_le_iff₀ (by linarith [ht true, ht false] :
    0 < 1 + ((1 / 2) * t true + (1 / 2) * t false))).2
  nlinarith [sq_nonneg (t true - 1), ht false]

-- The active patch satisfies the marginal value equation while the skipped patch does not.
example : skipped.stay 0 false = 0 ∧ skipped.slope true (0, 1) = 2 ∧
    skipped.slope false (0, 0) ≠ 2 := by
  refine ⟨rfl, ?_, ?_⟩
  · have h := skipped.slope_eq_rate skipped_optimal (by norm_num [Habitat.meanTravel, skipped])
      true (by norm_num [skipped]) (by dsimp [skipped]; fun_prop)
    rw [skipped_rate] at h
    convert h using 1 <;> norm_num [skipped]
  · norm_num [Habitat.slope, skipped]
