/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.RiemannThetaDavidBound

open Complex Matrix
open scoped Real

variable {g : ℕ}

-- For `g = 1`, `μ₁ = 1`, so `c₀ = 1`.
example : Siegel.davidC₀ 1 = 1 := by
  simp [Siegel.davidC₀, minkowskiReducedConst]

-- For `g = 0`, `c₀ = 0`.
example : Siegel.davidC₀ 0 = 0 := by
  simp [Siegel.davidC₀]

-- Condition S. 3 holds for every `1 × 1` matrix, so `Im τ` is reduced.
example (τ : Matrix (Fin 1) (Fin 1) ℂ) : (τ.map im).IsMinkowskiReduced :=
  (Siegel.siegelS3_of_eq_one τ).isMinkowskiReduced

-- David's Lemma 6.1 in the form used by `Siegel.thetaNorm_sq_le_of_diag`.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.fundamentalDomain g) (v : Fin g → ℝ) :
    Siegel.davidC₀ g * ∑ i, (τ i i).im * v i ^ 2 ≤ v ⬝ᵥ (τ.map im) *ᵥ v :=
  Siegel.inv_mul_sum_le_of_mem_fundamentalDomain hτ v

-- David's numerical constant for `g = 2`: `(1/2)^8 ≤ c₀ = 1/8`.
example : (1 / 2 : ℝ) ^ (((2 : ℕ) : ℝ) ^ 3 / 2 + 4) ≤ Siegel.davidC₀ 2 :=
  Siegel.one_half_rpow_le_davidC₀ two_pos

-- The bound at `z = 0`.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.fundamentalDomain g) :
    Siegel.thetaNorm τ 0 ^ 2 ≤ Siegel.davidThetaConst g * (τ.map im).det ^ (1 / 2 : ℝ) :=
  Siegel.thetaNorm_sq_le_pow_mul_det_rpow hτ 0

-- The constant written out.
example : Siegel.davidThetaConst g =
    (2 / (1 - Real.exp (-π * (Siegel.davidC₀ g * (√3 / 2))))) ^ (2 * g) :=
  rfl

-- For `g = 0` the constant is `1`.
example {τ : Matrix (Fin 0) (Fin 0) ℂ} (hτ : τ ∈ Siegel.fundamentalDomain 0) (z : Fin 0 → ℂ) :
    Siegel.thetaNorm τ z ^ 2 ≤ (τ.map im).det ^ (1 / 2 : ℝ) := by
  simpa [Siegel.davidThetaConst] using Siegel.thetaNorm_sq_le_pow_mul_det_rpow hτ z

-- Theta constants with characteristic.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.fundamentalDomain g)
    (m₁ m₂ : Fin g → ℝ) :
    Siegel.thetaCharNorm m₁ m₂ τ ^ 2 ≤ Siegel.davidThetaConst g * (τ.map im).det ^ (1 / 2 : ℝ) :=
  Siegel.thetaCharNorm_sq_le_pow_mul_det_rpow hτ m₁ m₂

-- The existence form: one constant for all `τ ∈ 𝔉_g` and all `z`.
example (g : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ τ ∈ Siegel.fundamentalDomain g, ∀ z : Fin g → ℂ,
    Siegel.thetaNorm τ z ^ 2 ≤ C * (τ.map im).det ^ (1 / 2 : ℝ) :=
  Siegel.exists_thetaNorm_sq_le_mul_det_rpow g
