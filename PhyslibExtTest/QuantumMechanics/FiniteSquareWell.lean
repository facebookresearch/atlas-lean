/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumMechanics.FiniteSquareWell.Phase
import PhyslibExt.QuantumMechanics.FiniteSquareWell.Exterior
import Mathlib.Tactic.Linter

/-!
# Checks for finite square well matching

## i. Thresholds and the exterior

The first odd level is not bound exactly at its threshold. A constant tail at zero
energy also cannot define a square-integrable state.
-/

open FiniteSquareWell Real MeasureTheory

example : ¬ levelPhase 1 (π / 2) < π / 2 := by
  rw [levelPhase_lt_depth_iff 1 (by positivity)]
  rw [show 2 * (π / 2) / π = 1 by field_simp]
  norm_num

example {q : ℝ} (hq : π / 2 < q) : levelPhase 1 q < q := by
  rw [levelPhase_lt_depth_iff 1 (by linarith [pi_pos]), Nat.lt_ceil, lt_div_iff₀ pi_pos]
  norm_num
  linarith

example {u : ℝ → ℂ} (h : MemLp u 2 volume) (c : ℂ) (hc : ∀ x ≥ (0 : ℝ), u x = c) : c = 0 := by
  exact (affine_tail_vanishes (B := 0) h (by simpa using hc)).1

#print axioms FiniteSquareWell.phase_is_level_iff
#print axioms FiniteSquareWell.tendsto_levelPhase
#print axioms FiniteSquareWell.oscillatory_tail_vanishes
#print axioms FiniteSquareWell.exponential_tail_decays

#lint only unusedArguments in PhyslibExt.QuantumMechanics.FiniteSquareWell.Phase
#lint only unusedArguments in PhyslibExt.QuantumMechanics.FiniteSquareWell.Transfer
#lint only unusedArguments in PhyslibExt.QuantumMechanics.FiniteSquareWell.Exterior
