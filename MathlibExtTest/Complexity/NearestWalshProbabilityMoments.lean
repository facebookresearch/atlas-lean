/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NearestWalshProbabilityMoments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (c : Finset (Fin n) → ℝ) :
    ∃ g : BoolCube n → ℝ, (∀ x, 0 ≤ g x) ∧ (𝔼 x, g x) = 1 ∧
      ∀ h : BoolCube n → ℝ, (∀ x, 0 ≤ h x) → (𝔼 x, h x) = 1 →
      (∑ S, (boolFourierCoeff n h S - c S)^2) = (∑ S, (boolFourierCoeff n g S - c S)^2) → h = g := by
  obtain ⟨t,⟨pos,mass⟩,_,best⟩ := nearest_walsh_probability_moments c
  exact ⟨_,pos,mass,fun h b u hit => ((best h ⟨b,u⟩).2.mp hit)⟩
