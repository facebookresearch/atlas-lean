/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FixedMeanCubeEnergyMaximum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example (f : BoolCube 2 → ℝ) (bounded : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    (mass : (∑ x, f x) = 3 / 2) : (∑ x, f x^2) ≤ 5 / 4 := by
  have h := (fixed_mean_cube_energy_maximum (n := 2) 1 (1/2)
    (by norm_num) (by norm_num)).1.2
  have fit : (∑ x, f x) = (1:ℕ) + (1:ℝ)/2 := by rw [mass]; norm_num
  have e := h (show ∃ g : BoolCube 2 → ℝ, ((∀ x, g x ∈ Set.Icc (0:ℝ) 1) ∧
    (∑ x, g x) = (1:ℕ) + (1:ℝ)/2) ∧ (∑ x, g x^2) = ∑ x, f x^2 from
    ⟨f,⟨bounded, fit⟩,rfl⟩)
  norm_num at e ⊢; linarith
