/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FirstMomentCollisionsForThreeFiniteSpecializationsOfOnePlusXPlusY

import Mathlib

open Finset MetaMathlibExt

example : ∃ t : Fin 3 → ℕ → ℕ,
    ((Ico 2 127).filter (fun k ↦ t 2 k = 13)).card = 2 := by
  obtain ⟨t, _, h⟩ := first_moment_collisions_for_three_finite_specializations_of_one_plus_x_plus_y
  exact ⟨t, h 2 13⟩
