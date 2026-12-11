/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.GeneralizedPredatorPreyFloquet

/-! Unequal prey and predator scales distinguish the off-diagonal factors in the Jacobian. -/

open GeneralizedPredatorPrey

example : jacobian ![3, 5, 7, 11] ![2, 3, 4, 5] = !![-7, -20; 21, -23] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [jacobian]

example : moduliField ![3, 5, 7, 11] ![2, 3, 4, 5] = ![-6, -100, -126, -176] := by
  funext i
  fin_cases i <;> norm_num [moduliField]

-- Normalizing the Lotka–Volterra field at (2,3) fixes the reference orbit at unit densities.
example : (Rates.mk id (fun z ↦ z.1 * z.2) id).normalizedField (2, 3) (1, 1) = 0 := by
  funext i
  fin_cases i <;> norm_num [Rates.normalizedField, Rates.scale]

-- A constant scale of two and elasticity of three contribute four, not six.
example : alignment (by norm_num : (0 : ℝ) < 5) (fun _ ↦ 2) (fun _ ↦ 3) = 4 := by
  rw [(alignment_formulas _ continuous_const continuous_const (fun _ ↦ rfl) (fun _ ↦ rfl)).1]
  norm_num
