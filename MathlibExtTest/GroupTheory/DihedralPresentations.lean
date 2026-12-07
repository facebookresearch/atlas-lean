/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.DihedralPresentations

/-! Tests for the two presentations at `n = 3`, where `1` and `-1` are distinct in `ZMod 3`. -/

open DihedralGroup

local notation "a₃" => PresentedGroup.of (rels := rotationReflectionRelators 3) false
local notation "b₃" => PresentedGroup.of (rels := rotationReflectionRelators 3) true
local notation "x₃" => PresentedGroup.of (rels := reflectionRelators 3) false
local notation "y₃" => PresentedGroup.of (rels := reflectionRelators 3) true

private lemma zero_sub_one_three : (0 : ZMod 3) - 1 = 2 := by decide

-- Check both product orders using the generator images and Mathlib's multiplication laws.
example :
    rotationReflectionEquiv 3 (a₃ * b₃) = sr 2 ∧
    rotationReflectionEquiv 3 (b₃ * a₃) = sr 1 ∧
    reflectionEquiv 3 (x₃ * y₃) = r 1 ∧
    reflectionEquiv 3 (y₃ * x₃) = r 2 := by
  obtain ⟨ha, hb, hx, hy, _⟩ := presentations 3 (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      _ = r 1 * sr 0 := by rw [map_mul, ha, hb]
      _ = sr (0 - 1) := r_mul_sr _ _
      _ = sr 2 := congrArg sr zero_sub_one_three
  · rw [map_mul, hb, ha, sr_mul_r, zero_add]
  · rw [map_mul, hx, hy, sr_mul_sr, sub_zero]
  · calc
      _ = sr 1 * sr 0 := by rw [map_mul, hy, hx]
      _ = r (0 - 1) := sr_mul_sr _ _
      _ = r 2 := congrArg r zero_sub_one_three

example : a₃ ^ (1 : ℕ) ≠ a₃ ^ (2 : ℕ) := by
  obtain ⟨_, _, _, _, hinj⟩ := presentations 3 (by decide)
  intro h
  have hidx : (Sum.inl (1 : Fin 3) : Fin 3 ⊕ Fin 3) = Sum.inl 2 := hinj h
  exact (by decide : (Sum.inl (1 : Fin 3) : Fin 3 ⊕ Fin 3) ≠ Sum.inl 2) hidx

example : a₃ ^ (1 : ℕ) ≠ a₃ ^ (2 : ℕ) * b₃ := by
  obtain ⟨_, _, _, _, hinj⟩ := presentations 3 (by decide)
  intro h
  have hidx : (Sum.inl (1 : Fin 3) : Fin 3 ⊕ Fin 3) = Sum.inr 2 := hinj h
  cases hidx
