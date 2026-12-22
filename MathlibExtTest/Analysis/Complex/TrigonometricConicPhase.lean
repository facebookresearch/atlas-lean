/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Complex.TrigonometricConicPhase
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

open Complex Set

-- Lebl II, Exercise 11.4.6: the identity holds for arbitrary complex arguments.
example (z : ℂ) : cos z ^ 2 + sin z ^ 2 = 1 := cos_sq_add_sin_sq z

-- The joint fiber over (1,0) is exactly the real period lattice.
example (z : ℂ) : (cos z = 1 ∧ sin z = 0) ↔ ∃ k : ℤ, z = k * (2 * (Real.pi : ℂ)) := by
  simpa using (cos_sin_eq_iff_log_add_period (c := 1) (s := 0) (by norm_num) z).2

-- A nonreal pair: (5/4,3i/4) has encoding 1/2 and nearest squared distance 5/8.
-- Here the minimum is strictly positive, and only the integral periods attain it.
example : let c : ℂ := 5 / 4
    let s : ℂ := (3 / 4) * I
    let D := fun t : ℝ => ‖c - (Real.cos t : ℂ)‖ ^ 2 + ‖s - (Real.sin t : ℂ)‖ ^ 2
    IsLeast (range D) (5 / 8) ∧ ∀ t, D t = 5 / 8 ↔ ∃ k : ℤ, t = k * (2 * Real.pi) := by
  intro c s D
  have h : c ^ 2 + s ^ 2 = 1 := by dsimp [c,s]; rw [mul_pow, I_sq]; norm_num
  have he : c + s * I = ((1 / 2 : ℝ) : ℂ) := by dsimp [c,s]; rw [mul_assoc, I_mul_I]; push_cast; ring
  have ha : (c + s * I).arg = 0 := by rw [he]; exact arg_ofReal_of_nonneg (by norm_num)
  obtain ⟨hm, hiff⟩ := min_sq_dist_real_phase h
  have hz := (hiff 0).mpr ⟨0, by simp [ha]⟩
  have hd : D 0 = 5 / 8 := by
    dsimp [D,c,s]; simp only [Real.cos_zero, Real.sin_zero, ofReal_one, ofReal_zero, sub_zero,
      norm_mul, Complex.norm_I, mul_one, norm_div, norm_ofNat]
    norm_num [show (5 / 4 - 1 : ℂ) = 1 / 4 by norm_num, norm_div]
  change D 0 = _ at hz
  rw [← hz, hd] at hm hiff
  exact ⟨hm, fun t => by simpa only [ha, zero_add] using hiff t⟩
