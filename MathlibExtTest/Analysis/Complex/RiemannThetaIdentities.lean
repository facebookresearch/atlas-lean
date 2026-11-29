/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.RiemannThetaIdentities

open Complex Matrix Filter Topology

variable {g : ℕ}

-- `θ(τ, ·)` is periodic with respect to `ℤ^g`.
example (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (b : Fin g → ℤ) :
    Javanpeykar.riemannTheta (z + fun i ↦ (b i : ℂ)) τ = Javanpeykar.riemannTheta z τ :=
  Siegel.riemannTheta_add_intCast τ z b

-- Quasi-periodicity with respect to `τℤ^g`, at `z = 0`.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace g) (a : Fin g → ℤ) :
    Javanpeykar.riemannTheta (τ *ᵥ fun i ↦ (a i : ℂ)) τ =
      cexp (-(Real.pi * I * ((fun i ↦ (a i : ℂ)) ⬝ᵥ τ *ᵥ fun i ↦ (a i : ℂ)))) *
        Javanpeykar.riemannTheta 0 τ := by
  simpa using Siegel.riemannTheta_add_mulVec_intCast hτ 0 a

-- The characteristic `(0, 0)` recovers `θ`.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace g) (z : Fin g → ℂ) :
    Siegel.riemannThetaChar 0 0 τ z = Javanpeykar.riemannTheta z τ := by
  simpa using Siegel.riemannThetaChar_eq_exp_mul_riemannTheta hτ 0 0 z

-- The norm of a theta constant with characteristic is a value of `‖θ‖`.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace g)
    (m₁ m₂ : Fin g → ℝ) :
    Siegel.thetaCharNorm m₁ m₂ τ = Siegel.thetaNorm τ (τ *ᵥ (ofReal ∘ m₁) + ofReal ∘ m₂) :=
  Siegel.thetaCharNorm_eq_thetaNorm hτ m₁ m₂

-- `‖θ‖(τ, ·)` is invariant under `τℤ^g`.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace g) (z : Fin g → ℂ)
    (a : Fin g → ℤ) :
    Siegel.thetaNorm τ (z + τ *ᵥ fun i ↦ (a i : ℂ)) = Siegel.thetaNorm τ z := by
  have h := Siegel.thetaNorm_add_lattice hτ z a 0
  rwa [show (fun i : Fin g ↦ ((0 : Fin g → ℤ) i : ℂ)) = 0 from funext fun _ ↦ by simp,
    add_zero] at h

-- `2ⁿ τ` stays in the Siegel upper half space, and `θ(2ⁿ τ, 0) → 1`.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace g) (n : ℕ) :
    (2 : ℝ) ^ n • τ ∈ Siegel.upperHalfSpace g :=
  Siegel.smul_mem_upperHalfSpace hτ (by positivity)

example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace g) :
    Tendsto (fun n : ℕ ↦ Javanpeykar.riemannTheta 0 ((2 : ℝ) ^ n • τ)) atTop (𝓝 1) :=
  Siegel.tendsto_riemannTheta_two_pow_smul hτ

-- The reduction to half-integral characteristics, for `r = 2`.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace g) :
    ∃ a b : Fin g → ℤ, (∀ i, 0 ≤ a i ∧ a i < 2) ∧ (∀ i, 0 ≤ b i ∧ b i < 2) ∧
      ∀ m₁ m₂ : Fin g → ℝ, (∀ i, m₁ i = 0 ∨ m₁ i = 1 / 2) → (∀ i, m₂ i = 0 ∨ m₂ i = 1 / 2) →
        (τ.map im).det ^ (1 / 2 : ℝ) * ‖Siegel.riemannThetaChar m₁ m₂ τ 0‖ ^ 2 ≤
          Siegel.thetaNorm τ ((1 / 2 : ℂ) • (τ *ᵥ (fun i ↦ (a i : ℂ)) + fun i ↦ (b i : ℂ))) ^ 2 := by
  simpa using Siegel.exists_forall_halfChar_le_thetaNorm_sq hτ (r := 2) even_two two_pos

-- The characteristic `(0, 0)` with `r = 2`: `‖θ‖(τ, 0)² = det(Im τ)^{1/2} |θ(τ, 0)|²`.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace g) :
    Siegel.thetaNorm τ 0 ^ 2 = (τ.map im).det ^ (1 / 2 : ℝ) * ‖Javanpeykar.riemannTheta 0 τ‖ ^ 2 := by
  obtain ⟨-, -, -, -, -, h⟩ := Siegel.exists_halfChar_eq_inv_smul hτ (r := 2) even_two two_pos
    (m₁ := 0) (m₂ := 0) (fun _ ↦ Or.inl rfl) (fun _ ↦ Or.inl rfl)
  simpa [Siegel.riemannThetaChar_zero] using h

-- Quasi-periodicity in one statement, here with `a = b`.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace g) (z : Fin g → ℂ)
    (a : Fin g → ℤ) :
    Javanpeykar.riemannTheta (z + fun i ↦ (a i : ℂ)) τ = Javanpeykar.riemannTheta z τ ∧
      Javanpeykar.riemannTheta (z + τ *ᵥ fun i ↦ (a i : ℂ)) τ =
        cexp (-(Real.pi * I * ((fun i ↦ (a i : ℂ)) ⬝ᵥ τ *ᵥ fun i ↦ (a i : ℂ))) -
          2 * Real.pi * I * ((fun i ↦ (a i : ℂ)) ⬝ᵥ z)) * Javanpeykar.riemannTheta z τ :=
  Siegel.riemannTheta_add_intCast_and_add_mulVec_intCast hτ z a a

-- The translate formula and the equality of norms, for the characteristic `(0, m₂)`: the
-- exponential factor is `1` and `θ_{(0, m₂)}(τ, z) = θ(τ, z + m₂)`.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace g) (z : Fin g → ℂ)
    (m₂ : Fin g → ℝ) :
    Siegel.riemannThetaChar 0 m₂ τ z = Javanpeykar.riemannTheta (z + ofReal ∘ m₂) τ ∧
      Siegel.thetaCharNorm 0 m₂ τ = Siegel.thetaNorm τ (ofReal ∘ m₂) := by
  have h := Siegel.riemannThetaChar_eq_exp_mul_riemannTheta_and_thetaCharNorm_eq_thetaNorm hτ z
    0 m₂
  have h0 : (ofReal ∘ (0 : Fin g → ℝ) : Fin g → ℂ) = 0 := funext fun _ ↦ by simp
  simpa [h0] using h

-- The translate formula at `z = 0` with both characteristic vectors, whose phase
-- `exp(iπ ᵗm₁ τ m₁ + 2iπ ᵗm₁ m₂)` has the mixed term `2iπ ᵗm₁ m₂`.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace g) (m₁ m₂ : Fin g → ℝ) :
    Siegel.riemannThetaChar m₁ m₂ τ 0 =
      cexp (Real.pi * I * ((ofReal ∘ m₁) ⬝ᵥ τ *ᵥ (ofReal ∘ m₁)) +
          2 * Real.pi * I * ((ofReal ∘ m₁) ⬝ᵥ (ofReal ∘ m₂))) *
        Javanpeykar.riemannTheta (τ *ᵥ (ofReal ∘ m₁) + ofReal ∘ m₂) τ := by
  have h := Siegel.riemannThetaChar_eq_exp_mul_riemannTheta hτ m₁ m₂ 0
  simp only [zero_add] at h
  exact h
