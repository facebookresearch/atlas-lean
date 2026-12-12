/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.SystemsBiology.BulkSurfaceDarcyEzrin
import Mathlib.Tactic.NormNum

open EzrinPolarization

private def rates : Kinetics := ⟨1, 1, 4, 1, 2, by norm_num, by norm_num, by norm_num,
  by norm_num, by norm_num⟩

-- Positive equilibrium below threshold, and its disappearance exactly at threshold.
example : rates.reaction 1 (1 / 2) = 0 := by
  rw [rates.reaction_eq_zero_iff_of_alpha_one rfl (by norm_num) (by norm_num)]
  norm_num [rates]

example {u : ℝ} (hu : 0 ≤ u) : rates.reaction 3 u = 0 ↔ u = 0 := by
  rw [rates.reaction_eq_zero_iff_of_alpha_one rfl (by norm_num) hu]
  norm_num [rates]

-- Saturation and the non-linear branch above saturation.
example : rates.reaction 1 1 = -2 ∧ rates.reaction 1 2 = -5 := by
  norm_num [rates, Kinetics.reaction, Kinetics.desorption, Kinetics.adsorption, Real.rpow_two]

-- At the saddle-node for α = 2 the double positive root must not be lost.
example : ({ rates with α := 2, coop_pos := by norm_num } : Kinetics).reaction 0 (1 / 2) = 0 := by
  norm_num [rates, Kinetics.reaction, Kinetics.desorption, Kinetics.adsorption, Real.rpow_two]

-- The reduced, frozen-reservoir model need not conserve membrane mass.
example : rates.reaction 0 (1 / 2) = 1 / 2 := by
  norm_num [rates, Kinetics.reaction, Kinetics.desorption, Kinetics.adsorption]
