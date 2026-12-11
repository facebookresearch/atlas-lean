/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.BrainWiringConductionDelay
import Mathlib.Tactic.NormNum

/-! # Checks of local optimality and global diameter cancellation -/

open BrainWiring Set

-- Changing the exponent from one-half to one-third moves the optimum from one-third to one-half.
example : localDelay 8 3 2 (1 / 3) (1 / 2) ≤ localDelay 8 3 2 (1 / 3) (3 / 4) := by
  have h := (localDelay_minimum 8 (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 2)
    (θ := 1 / 3) ⟨by norm_num, by norm_num⟩).2
  convert isMinOn_iff.mp h (3 / 4) ⟨by norm_num, by norm_num⟩ using 1 <;> norm_num

-- The normalized optimal geometry for eight neurons and synapse volume six.
example : localPathLength 8 6 (1 / 3) ^ 3 = 1152 ∧ localDiameter 6 (1 / 3) ^ 3 = 8 := by
  obtain ⟨_, hL, hd, _⟩ := cable_scaling 8 (by norm_num : (0 : ℝ) < 6) (by norm_num : (0 : ℝ) < 1)
  constructor <;> norm_num at * <;> assumption

-- With nonunit geometric factors, both a unit-diameter axon and a five-times-thicker one
-- give the same delay; their lengths and occupied volumes differ.
example : (6 : ℝ) / (2 * 1) = 30 / (2 * 5) := by
  have h₁ := (global_scaling 9 2 2 (L := 6) (D := 1) (V := 108) (B := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  have h₂ := (global_scaling 9 2 2 (L := 30) (D := 5) (V := 13500) (B := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  exact h₁.trans h₂.symm
