/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.RiemannThetaDuplication

open Complex Matrix

variable {g : ℕ}

-- The half-integral vectors are exactly the vectors with entries in `{0, 1/2}`.
example (e : Fin g → Fin 2) (i : Fin g) :
    Siegel.halfChar e i = 0 ∨ Siegel.halfChar e i = 1 / 2 :=
  Siegel.halfChar_apply_eq_zero_or e i

example : Siegel.halfChar (fun _ : Fin 3 ↦ (1 : Fin 2)) = fun _ ↦ 1 / 2 := by
  ext i
  simp [Siegel.halfChar]

-- Shifting the second characteristic by an integral vector does not change the norm.
example (c d : Fin g → ℝ) (τ : Matrix (Fin g) (Fin g) ℂ) (k : Fin g → ℤ) :
    ‖Siegel.riemannThetaChar c (d + fun i ↦ (k i : ℝ)) τ 0‖ =
      ‖Siegel.riemannThetaChar c d τ 0‖ :=
  Siegel.norm_riemannThetaChar_add_intCast c d τ k

-- With first characteristic `0`, the shift does not change the value.
example (d : Fin g → ℝ) (τ : Matrix (Fin g) (Fin g) ℂ) (k : Fin g → ℤ) :
    Siegel.riemannThetaChar 0 (d + fun i ↦ (k i : ℝ)) τ 0 = Siegel.riemannThetaChar 0 d τ 0 := by
  simpa using Siegel.riemannThetaChar_add_intCast 0 d τ k

-- The duplication formula with `β = β' = 0`: `θ(τ, 0)² = ∑_ε θ[ε/2, 0](2τ)²`.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace g) :
    Javanpeykar.riemannTheta 0 τ ^ 2 =
      ∑ ε : Fin g → Fin 2, Siegel.riemannThetaChar (Siegel.halfChar ε) 0 ((2 : ℝ) • τ) 0 ^ 2 := by
  have h := Siegel.riemannThetaChar_mul_riemannThetaChar hτ 0 0
  simp only [add_zero, sub_zero, Siegel.riemannThetaChar_zero] at h
  simpa [sq] using h

-- The duplication inequality, its iterate, and `F(τ) ≥ 1`.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace g) :
    Siegel.halfCharMax ((2 : ℝ) • τ) ≤ Siegel.halfCharMax τ :=
  Siegel.halfCharMax_two_smul_le hτ

example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace g) :
    Siegel.halfCharMax ((2 : ℝ) ^ 3 • τ) ≤ Siegel.halfCharMax τ :=
  Siegel.halfCharMax_two_pow_smul_le hτ 3

example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace g) :
    1 ≤ Siegel.halfCharMax τ :=
  Siegel.one_le_halfCharMax hτ

-- `F` bounds every theta constant with characteristic in `{0, 1/2}^{2g}`, in particular `θ(τ, 0)`.
example (τ : Matrix (Fin g) (Fin g) ℂ) : ‖Javanpeykar.riemannTheta 0 τ‖ ≤ Siegel.halfCharMax τ := by
  simpa [Siegel.riemannThetaChar_zero] using
    Siegel.norm_riemannThetaChar_le_halfCharMax τ (m₁ := 0) (m₂ := 0)
      (fun _ ↦ Or.inl rfl) (fun _ ↦ Or.inl rfl)

-- The theta constants of `2τ` are bounded by those of `τ` with first characteristic `0`.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace g) (c d : Fin g → Fin 2) :
    ‖Siegel.riemannThetaChar (Siegel.halfChar c) (Siegel.halfChar d) ((2 : ℝ) • τ) 0‖ ≤
      Siegel.halfCharMax τ :=
  Siegel.norm_riemannThetaChar_two_smul_le hτ
    (fun b ↦ by simpa using Siegel.norm_riemannThetaChar_halfChar_le_halfCharMax τ 0 b) c d

-- The lower bound for the norm of `θ` at a `2`-torsion point.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace g) :
    ∃ a b : Fin g → ℤ, (∀ i, 0 ≤ a i ∧ a i < 2) ∧ (∀ i, 0 ≤ b i ∧ b i < 2) ∧
      (τ.map im).det ^ (1 / 2 : ℝ) ≤
        Siegel.thetaNorm τ ((1 / 2 : ℂ) • (τ *ᵥ (fun i ↦ (a i : ℂ)) + fun i ↦ (b i : ℂ))) ^ 2 := by
  simpa using Siegel.exists_det_rpow_le_thetaNorm_sq hτ (r := 2) even_two two_pos
