/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.LaplaceTransform.LinearSystem

/-!
# Regression tests for Laplace transforms of linear systems
-/

open MeasureTheory Set LaplaceTransform
open scoped Matrix Matrix.Norms.Operator

private theorem zeroMatrixBound (t : ℝ) (_ : 0 ≤ t) :
    ‖NormedSpace.exp (t • (0 : Matrix (Fin 1) (Fin 1) ℂ))‖ ≤ 1 * Real.exp (0 * t) := by
  simp

private theorem inv_two_smul_one :
    ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ = (1 / 2 : ℂ) • 1 := by
  apply Matrix.inv_eq_right_inv
  rw [smul_mul_smul_comm, one_mul]
  rw [show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul]

-- The transform of eᵗ at s = 2 is 1. Obtain the growth constant from the spectrum,
-- rather than supplying a bound as a hypothesis of the spectral theorem.
example : HasLaplace (fun t : ℝ ↦ NormedSpace.exp (t • (1 : Matrix (Fin 1) (Fin 1) ℂ)))
    2 1 := by
  obtain ⟨M, _, hbound⟩ := Matrix.exists_norm_exp_smul_le (1 : Matrix (Fin 1) (Fin 1) ℂ)
    (α := 3 / 2) (by
      intro z hz
      have heq : z = 1 := by
        simpa [Polynomial.IsRoot, Matrix.charpoly_one, sub_eq_zero] using hz
      rw [heq]
      norm_num)
  have h := (hasLaplace_matrixExp (1 : Matrix (Fin 1) (Fin 1) ℂ) hbound
    (s := 2) (by norm_num)).2
  have heq : (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - 1 = 1 := by
    rw [two_smul, add_sub_cancel_right]
  simpa only [heq, inv_one] using h

-- Zero input does not discard the contribution of the nonzero initial state.
example :
    HasLaplace (ControlTheory.stateResponse (0 : Matrix (Fin 1) (Fin 1) ℂ)
      (0 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ ↦ 6) 0) 2 (fun _ ↦ 3) := by
  have hu : LocallyIntegrableOn (0 : ℝ → Fin 1 → ℂ) (Ici 0) := locallyIntegrableOn_zero
  have h := (hasLaplace_stateResponse (0 : Matrix (Fin 1) (Fin 1) ℂ)
    (0 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ ↦ 6) (u := 0) (α := 0) (β := 0)
    (K := 0) (s := 2) zeroMatrixBound hu (by simp) (by norm_num)).2
  have heq : ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - 0)⁻¹ *ᵥ (fun _ ↦ 6) =
      (fun _ ↦ 3) := by
    rw [sub_zero, inv_two_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
    funext i
    norm_num [Pi.smul_apply, smul_eq_mul]
  simpa only [Matrix.zero_mulVec, add_zero, heq] using h

-- Two input channels, one state and one output. With A = 0, C = 1 and B = D,
-- the zero-state transfer matrix at s = 2 is (3/2) • B.
example (B : Matrix (Fin 1) (Fin 2) ℂ) (u : ℝ → Fin 2 → ℂ) {K : ℝ}
    (hu : LocallyIntegrableOn u (Ici 0)) (hU : ∀ t : ℝ, 0 ≤ t → ‖u t‖ ≤ K) :
    HasLaplace (fun t ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ
      ControlTheory.stateResponse 0 B 0 u t + B *ᵥ u t) 2
      (((3 / 2 : ℂ) • B) *ᵥ laplace u 2) := by
  have h := hasLaplace_zeroState_output (0 : Matrix (Fin 1) (Fin 1) ℂ) B
    (1 : Matrix (Fin 1) (Fin 1) ℂ) B (α := 0) (β := 0) (s := 2)
    zeroMatrixBound hu (by simpa using hU) (by norm_num)
  have heq : (1 : Matrix (Fin 1) (Fin 1) ℂ) * ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - 0)⁻¹ *
      B + B = (3 / 2 : ℂ) • B := by
    rw [sub_zero, inv_two_smul_one, one_mul, Matrix.smul_mul, Matrix.one_mul]
    calc
      (1 / 2 : ℂ) • B + B = (1 / 2 : ℂ) • B + (1 : ℂ) • B := by rw [one_smul]
      _ = (3 / 2 : ℂ) • B := by rw [← add_smul, show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num]
  simpa only [heq] using h

-- Empty state space: every exponent works, with no nonemptiness assumption.
example (α : ℝ) : ∃ M : ℝ, 1 ≤ M ∧ ∀ t : ℝ, 0 ≤ t →
    ‖NormedSpace.exp (t • (0 : Matrix (Fin 0) (Fin 0) ℂ))‖ ≤ M * Real.exp (α * t) :=
  Matrix.exists_norm_exp_smul_le (0 : Matrix (Fin 0) (Fin 0) ℂ) (by simp [Polynomial.IsRoot])

-- A zero prefactor is a genuine exponential bound for the empty matrix.
example : IsUnit ((2 : ℂ) • (1 : Matrix (Fin 0) (Fin 0) ℂ) - 0) := by
  exact (hasLaplace_matrixExp (0 : Matrix (Fin 0) (Fin 0) ℂ) (M := 0) (α := 0)
    (fun t _ ↦ by
      have h : NormedSpace.exp (t • (0 : Matrix (Fin 0) (Fin 0) ℂ)) = 0 :=
        Matrix.ext fun i _ ↦ Fin.elim0 i
      simp only [h, norm_zero, zero_mul, le_refl]) (s := 2) (by norm_num)).1

example : IsUnit ((1 / 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - 1) ∧
    ¬ LaplaceConvergent (fun t : ℝ ↦ NormedSpace.exp (t • (1 : Matrix (Fin 1) (Fin 1) ℂ)))
      (1 / 2 : ℂ) :=
  invertible_not_laplaceConvergent
