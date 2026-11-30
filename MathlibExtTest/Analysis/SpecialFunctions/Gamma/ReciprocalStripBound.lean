/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.Gamma.ReciprocalStripBound

open Complex Real

-- The strip `-3/2 ≤ Re s ≤ 7/2`.
example : ∃ C, ∀ s : ℂ, -3 / 2 ≤ s.re → s.re ≤ 7 / 2 → 1 ≤ |s.im| →
    ‖(Gamma s)⁻¹‖ ≤ C * Real.exp (π * |s.im|) :=
  exists_norm_inv_Gamma_le_exp_mul_abs_im (-3 / 2) (7 / 2)

-- The constant is nonnegative once the strip meets the region `|Im s| ≥ 1`.
example (σ₀ σ₁ : ℝ) (h : σ₀ ≤ σ₁) :
    ∃ C, 0 ≤ C ∧ ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ σ₁ → 1 ≤ |s.im| →
      ‖(Gamma s)⁻¹‖ ≤ C * Real.exp (π * |s.im|) := by
  obtain ⟨C, hC⟩ := exists_norm_inv_Gamma_le_exp_mul_abs_im σ₀ σ₁
  refine ⟨C, ?_, hC⟩
  have h1 := hC (σ₀ + I) (by simp) (by simpa using h) (by simp)
  have h2 : 0 < Real.exp (π * |(σ₀ + I : ℂ).im|) := Real.exp_pos _
  by_contra hneg
  have : C * Real.exp (π * |(σ₀ + I : ℂ).im|) < 0 :=
    mul_neg_of_neg_of_pos (lt_of_not_ge hneg) h2
  linarith [norm_nonneg (Gamma (σ₀ + I))⁻¹]
