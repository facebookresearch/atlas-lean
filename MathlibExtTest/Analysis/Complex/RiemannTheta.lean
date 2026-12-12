/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.RiemannTheta

open Complex Matrix
open scoped Real

variable {g : ℕ}

-- The theta series converges absolutely on the Siegel upper half space, with sum `θ(τ, z)`.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace g) (z : Fin g → ℂ) :
    HasSum (fun n : Fin g → ℤ ↦ Siegel.thetaTerm τ z fun i ↦ (n i : ℝ))
      (Javanpeykar.riemannTheta z τ) :=
  (Javanpeykar.summable_norm_riemannTheta_term τ hτ.2 z).of_norm.hasSum

-- Normal convergence on the sets `|Im zᵢ| ≤ S`.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace g) (S : ℝ) :
    ∃ u : (Fin g → ℤ) → ℝ, Summable u ∧ ∀ z : Fin g → ℂ, (∀ i, |(z i).im| ≤ S) →
      ∀ n, ‖Siegel.thetaTerm τ z fun i ↦ (n i : ℝ)‖ ≤ u n :=
  Siegel.exists_summable_bound_riemannTheta_term hτ S

-- The series with characteristics converge absolutely.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace g) (m₁ m₂ : Fin g → ℝ)
    (z : Fin g → ℂ) :
    Summable fun n : Fin g → ℤ ↦ Siegel.thetaTerm τ (z + ofReal ∘ m₂) fun i ↦ (n i : ℝ) + m₁ i :=
  (Siegel.hasSum_riemannThetaChar hτ m₁ m₂ z).summable

-- `θ(τ, ·)` is holomorphic, hence continuous.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace g) :
    Continuous fun z ↦ Javanpeykar.riemannTheta z τ :=
  (Siegel.differentiable_riemannTheta hτ).continuous

-- The characteristic `(0, 0)` gives `θ`.
example (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    Siegel.riemannThetaChar 0 0 τ z = Javanpeykar.riemannTheta z τ :=
  Siegel.riemannThetaChar_zero τ z

-- For `g = 1`, `θ` is Jacobi's theta function.
example (τ : Matrix (Fin 1) (Fin 1) ℂ) (z : Fin 1 → ℂ) :
    Javanpeykar.riemannTheta z τ = jacobiTheta₂ (z 0) (τ 0 0) :=
  Siegel.riemannTheta_one τ z

-- For `g = 0`, the only index is `n = 0` and `θ = 1`.
example (τ : Matrix (Fin 0) (Fin 0) ℂ) (z : Fin 0 → ℂ) : Javanpeykar.riemannTheta z τ = 1 := by
  simp [Siegel.riemannTheta_eq_tsum_thetaTerm, Siegel.thetaTerm, dotProduct]

/-! ### The norms at `τ = (16i)` -/

private theorem map_im_sixteen_I :
    (!![16 * I] : Matrix (Fin 1) (Fin 1) ℂ).map im = !![(16 : ℝ)] := by
  ext i j
  fin_cases i
  fin_cases j
  simp

private theorem det_sixteen_rpow : (!![(16 : ℝ)]).det ^ (1 / 4 : ℝ) = 2 := by
  rw [det_fin_one_of, show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num

-- For `g = 1`, `τ = (16i)` and `z = (i)`: `det(Im τ)^{1/4} = 2` and
-- `ᵗ(Im z) (Im τ)⁻¹ (Im z) = 1/16`, so `‖θ‖(τ, z) = 2 exp(-π/16) |θ(τ, z)|`.
example : Siegel.thetaNorm !![16 * I] ![I] =
    2 * Real.exp (-π / 16) * ‖Javanpeykar.riemannTheta ![I] !![16 * I]‖ := by
  have hinv : (!![(16 : ℝ)])⁻¹ = !![(1 / 16 : ℝ)] := by
    refine inv_eq_left_inv ?_
    ext i j
    fin_cases i
    fin_cases j
    norm_num
  rw [Siegel.thetaNorm, map_im_sixteen_I, det_sixteen_rpow, hinv]
  congr 3
  simp [dotProduct, mulVec]
  ring

-- At the same `τ`, the norm of a theta constant with characteristic is `2 |θ_{(m₁, m₂)}(τ, 0)|`.
example (m₁ m₂ : Fin 1 → ℝ) :
    Siegel.thetaCharNorm m₁ m₂ !![16 * I] = 2 * ‖Siegel.riemannThetaChar m₁ m₂ !![16 * I] 0‖ := by
  rw [Siegel.thetaCharNorm, map_im_sixteen_I, det_sixteen_rpow]
