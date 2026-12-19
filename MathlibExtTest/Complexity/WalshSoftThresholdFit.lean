/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WalshSoftThresholdFit
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (u : ℝ) (hu : 0 ≤ u)
    (small : ∀ S, |boolFourierCoeff n f S| ≤ u) :
    ∃ g : BoolCube n → ℝ, (∀ x,g x=0) ∧ ∀ S,boolFourierCoeff n g S=0 := by
  obtain ⟨g,_,zero,_,_⟩ := walsh_soft_threshold_fit f u hu
  have z S := (zero S).mpr (small S)
  refine ⟨g,fun x => ?_,z⟩; rw [←sum_boolFourierCoeff_mul_cubeChi g x]; simp [z]
