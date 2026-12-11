/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.MarginalValueSensitivity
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
example : deriv moving.fitness 0 = 1 := by
  rw [Habitat.fitness_deriv moving_regular]
  have hf : (fun y => moving.meanGain y (moving.stay 0)) = fun y =>
      (1 + (1 : ℝ)) * (2 + y) - (1 - (1 + 2 * y)) ^ 2 := by
    funext y; simp [moving, Habitat.meanGain]
  have ht : moving.meanTravel = fun _ => 1 := by funext y; simp [Habitat.meanTravel, moving]
  have d := (((hasDerivAt_id' (0 : ℝ)).const_add 2).const_mul (1 + 1 : ℝ)).sub
    ((((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_add 1).const_sub 1 |>.pow 2)
  rw [hf, ht, deriv_const, d.deriv]
  norm_num [Habitat.cycle, Habitat.meanTravel, moving]
