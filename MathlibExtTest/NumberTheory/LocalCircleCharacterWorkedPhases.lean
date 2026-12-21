/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LocalCircleCharacterWorkedPhases

open MetaMathlibExt PadicInt

example [Fact (Nat.Prime 7)] (a : ℤ_[7]) (A : a ^ 2 = 2) (H : toZModPow 1 a = 3) :
    toZModPow 3 a = 108 := (local_circle_character_worked_phases.2.2.2.2 a A H).1

-- The circle-valued phase at `5` itself, so that a sign reversal of the exponent fails.
example [Fact (Nat.Prime 5)] : ∃ u : ℤ_[5], 2 * u = 21 ∧
    (ZMod.toCircle (toZModPow 2 u) : ℂ) = Complex.exp (2 * Real.pi * Complex.I * (23 / 25)) ∧
    (ZMod.toCircle (toZModPow 2 u) : ℂ) ≠
      Complex.exp (-(2 * Real.pi * Complex.I * (23 / 25))) := by
  obtain ⟨u, hu, h, -⟩ := local_circle_character_worked_phases.2.2.1
  have h' : (ZMod.toCircle (toZModPow 2 u) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (23 / 25)) := by
    dsimp only at h; rw [AddChar.compAddMonoidHom_apply] at h; push_cast at h; exact h
  refine ⟨u, hu, h', ?_⟩
  rw [h']; intro e
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp e
  have pi0 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have key : ((46 / 25 : ℚ) : ℂ) = ((n : ℚ) : ℂ) := by
    apply mul_left_cancel₀ pi0; push_cast; linear_combination hn
  have q : (46 / 25 : ℚ) = n := by exact_mod_cast key
  have : (46 : ℚ) = 25 * n := by rw [← q]; norm_num
  have : (46 : ℤ) = 25 * n := by exact_mod_cast this
  omega

-- The multiplier `34 ≡ 9 (mod 25)` gives the phase `e(7/25)`.
example [Fact (Nat.Prime 5)] : ∃ u : ℤ_[5], 2 * u = 21 ∧
    (ZMod.toCircle (toZModPow 2 (u * 34)) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (7 / 25)) := by
  obtain ⟨u, hu, -, hy⟩ := local_circle_character_worked_phases.2.2.1
  refine ⟨u, hu, ?_⟩
  have h := hy 34 (by rw [map_ofNat]; decide)
  dsimp only at h; rw [AddChar.compAddMonoidHom_apply] at h; push_cast at h; exact h
