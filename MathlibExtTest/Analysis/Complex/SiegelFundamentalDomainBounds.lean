/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.SiegelFundamentalDomainBounds

open Matrix

namespace Siegel

-- In genus one, `S_0` is Mathlib's `J = (0 -1; 1 0)`, the matrix `S` of `SL₂(ℤ)`.
example : coordinateS (0 : Fin 1) = Matrix.J (Fin 1) ℤ := by
  rw [coordinateS, Matrix.J]
  congr 1 <;> refine Matrix.ext fun a b => ?_ <;> fin_cases a <;> fin_cases b <;> rfl

-- In genus two, `λ τ + μ` for `S_0` is `(τ₀₀ τ₀₁; 0 1)`.
example (τ : Matrix (Fin 2) (Fin 2) ℂ) :
    (coordinateS (0 : Fin 2)).toBlocks₂₁.map (Int.cast : ℤ → ℂ) * τ +
      (coordinateS (0 : Fin 2)).toBlocks₂₂.map (Int.cast : ℤ → ℂ) = !![τ 0 0, τ 0 1; 0, 1] := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;>
    simp [coordinateS, Matrix.mul_apply, diagonal_apply, Pi.single_apply]

-- The same for `S_1`, whose determinant is `τ₁₁`.
example (τ : Matrix (Fin 2) (Fin 2) ℂ) :
    ((coordinateS (1 : Fin 2)).toBlocks₂₁.map (Int.cast : ℤ → ℂ) * τ +
      (coordinateS (1 : Fin 2)).toBlocks₂₂.map (Int.cast : ℤ → ℂ)).det = τ 1 1 :=
  det_coordinateS_denom 1 τ

-- `det Im(S_i · τ) = det(Im τ) / |τ_{i,i}|²`.
example (g : ℕ) (i : Fin g) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ upperHalfSpace g) :
    ((smul (coordinateS i) τ).map Complex.im).det =
      (τ.map Complex.im).det / Complex.normSq (τ i i) := by
  rw [det_map_im_smul (coordinateS_mem_Sp i) hτ, det_coordinateS_denom]

-- On `𝔉_g`, `|τ_{i,i}| ≥ 1` and `Im τ_{i,i} ≥ √3 / 2` for every `i`.
example (g : ℕ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ fundamentalDomain g) (i : Fin g) :
    1 ≤ ‖τ i i‖ := by
  have h := one_le_normSq_of_siegelS1 hτ.1 hτ.2.1 i
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (τ i i)]

example (g : ℕ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ fundamentalDomain g) (i : Fin g) :
    √3 / 2 ≤ (τ i i).im :=
  sqrt_three_div_two_le_im_of_mem_fundamentalDomain hτ i

-- The case of the first diagonal entry, here in genus three.
example {τ : Matrix (Fin 3) (Fin 3) ℂ} (hτ : τ ∈ fundamentalDomain 3) : √3 / 2 ≤ (τ 0 0).im :=
  sqrt_three_div_two_le_im_zero_zero hτ

-- In genus one, the bound is the classical `Im τ ≥ √3 / 2` on the fundamental domain of
-- `SL₂(ℤ)`.
example {τ : Matrix (Fin 1) (Fin 1) ℂ} (hτ : τ ∈ fundamentalDomain 1) : √3 / 2 ≤ (τ 0 0).im :=
  sqrt_three_div_two_le_im_zero_zero hτ

-- The bound for the first diagonal entry, the monotone diagonal and the bound for every
-- diagonal entry, in one statement; in genus two, `Im τ₀₀ ≤ Im τ₁₁`.
example {τ : Matrix (Fin 2) (Fin 2) ℂ} (hτ : τ ∈ fundamentalDomain 2) :
    √3 / 2 ≤ (τ 0 0).im ∧ (τ 0 0).im ≤ (τ 1 1).im ∧ √3 / 2 ≤ (τ 1 1).im := by
  obtain ⟨h0, hmono, hall⟩ := sqrt_three_div_two_le_im_zero_zero_and_monotone_im_diag hτ
  exact ⟨h0, hmono (Fin.zero_le 1), hall 1⟩

end Siegel
