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

-- A positive uniform solution satisfies the complete unforced reduced system, not just the ODE.
example (C : Cell 2) : C.IsReducedSolution rates 1 1 (fun _ => 3 / 4) (fun _ => 0)
    (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 3 / 4) := by
  refine ⟨zero_lt_one, zero_lt_one, fun _ _ => ⟨rfl, continuousOn_const⟩, ?_⟩
  intro t _
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨by simp, ⟨∅, isCompact_empty, Set.empty_subset _, by simp⟩, by simp, by simp,
      fun _ _ => contDiffAt_const, ?_⟩
    intro ψ _
    simp [Cell.darcyPairing]
  · intro x _
    exact ⟨by simp [gradient_fun_const], contDiffAt_const, differentiableAt_const _⟩
  · have hr : rates.reaction 0 (3 / 4) = 0 := by
      norm_num [rates, Kinetics.reaction, Kinetics.desorption, Kinetics.adsorption]
    intro φ _
    simp [Cell.membraneGrad, gradient_fun_const, hr]
