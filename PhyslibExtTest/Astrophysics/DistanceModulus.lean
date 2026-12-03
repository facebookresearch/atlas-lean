/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Astrophysics.DistanceModulus
import Mathlib.Tactic.NormNum

/-! # Tests for the extinction-free distance modulus -/

open Real WantedExt.Physics

-- At the reference distance, the magnitude difference vanishes and the inverse ratio is one.
example {L F₀ : ℝ} (hL : 0 < L) (hF₀ : 0 < F₀) :
    let F : ℝ → ℝ := fun d => L / (4 * π * d ^ 2)
    let m : ℝ → ℝ := fun d => -(5 / 2) * logb 10 (F d / F₀)
    m 10 - m 10 = 0 ∧ (10 : ℝ) ^ ((m 10 - m 10) / 5) = 1 := by
  intro F m
  obtain ⟨hmodulus, hinverse, _⟩ := distance_modulus hL hF₀ 10 (by norm_num)
  rw [show (10 : ℝ) / 10 = 1 by norm_num] at hmodulus hinverse
  simpa only [logb_one, mul_zero] using And.intro hmodulus hinverse.symm

-- The same source is five magnitudes fainter at 100 pc, and the inverse returns 100/10.
example {L F₀ : ℝ} (hL : 0 < L) (hF₀ : 0 < F₀) :
    let F : ℝ → ℝ := fun d => L / (4 * π * d ^ 2)
    let m : ℝ → ℝ := fun d => -(5 / 2) * logb 10 (F d / F₀)
    m 100 = m 10 + 5 ∧ (10 : ℝ) ^ ((m 100 - m 10) / 5) = 10 := by
  intro F m
  have hfainter := (distance_modulus hL hF₀ 10 (by norm_num)).2.2
  have hinverse := (distance_modulus hL hF₀ 100 (by norm_num)).2.1
  rw [show (10 : ℝ) * 10 = 100 by norm_num] at hfainter
  rw [show (100 : ℝ) / 10 = 10 by norm_num] at hinverse
  exact ⟨hfainter, hinverse.symm⟩
