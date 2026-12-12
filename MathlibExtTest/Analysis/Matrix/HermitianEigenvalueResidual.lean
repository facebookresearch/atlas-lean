/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.HermitianEigenvalueResidual
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the Hermitian eigenvalue residual bound

The computations use the diagonal entries of `diag(1, 4)` directly. They check a sharp bound
for the nonreal approximation `1 + I`, its perturbation `diag(I, 0)`, and a zero residual.
A vector with two nonzero coordinates also distinguishes the Euclidean norm from the sup norm.
-/

open InnerProductSpace Matrix Module.End WithLp
open scoped Matrix.Norms.L2Operator

namespace HermitianEigenvalueResidualTests

noncomputable section

local notation "V" => EuclideanSpace ℂ (Fin 2)
local notation "matrixOp" => toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)

private def A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 4]
private def u : V := EuclideanSpace.single 0 1
private def μ : ℂ := 1 + Complex.I

private lemma hA : A.IsHermitian := by
  rw [A, isHermitian_diagonal_iff]
  intro i
  fin_cases i <;> simp

private lemma hu : ‖u‖ = 1 := by
  simp [u, EuclideanSpace.single, PiLp.norm_single]

private lemma hu₀ : u ≠ 0 := by
  intro h
  have hnorm := hu
  simp [h] at hnorm

private lemma diagonal_apply_coord (d : Fin 2 → ℂ) (x : V) (i : Fin 2) :
    (matrixOp (diagonal d) x) i = d i * x i :=
  mulVec_diagonal d (ofLp x) i

private lemma Au : matrixOp A u = u := by
  ext i
  rw [A, diagonal_apply_coord]
  fin_cases i <;> simp [u, EuclideanSpace.single]

private lemma residual : matrixOp A u - μ • u = -Complex.I • u := by
  rw [Au, μ, add_smul, one_smul, sub_add_eq_sub_sub, sub_self, zero_sub, neg_smul]

-- At the nonreal approximate eigenvalue the bound is attained by the eigenvalue 1.
example : HasEigenvector (matrixOp A).toLinearMap (1 : ℂ) u ∧
    ‖(1 : ℂ) - μ‖ = ‖matrixOp A u - μ • u‖ := by
  refine ⟨hasEigenvector_iff.mpr ⟨mem_eigenspace_iff.mpr ?_, hu₀⟩, ?_⟩
  · change matrixOp A u = (1 : ℂ) • u
    simpa only [one_smul] using Au
  · rw [residual, μ, sub_add_eq_sub_sub, sub_self, zero_sub, norm_smul, hu, mul_one]

private lemma perturbation : -rankOne ℂ (matrixOp A u - μ • u) u =
    matrixOp (diagonal ![Complex.I, 0]) := by
  rw [residual]
  ext x i
  rw [diagonal_apply_coord]
  fin_cases i <;>
    simp [u, EuclideanSpace.inner_single_left, EuclideanSpace.single,
      mul_comm]

-- The perturbation is computed independently as diag(I, 0), with operator norm exactly 1.
example : let E := -rankOne ℂ (matrixOp A u - μ • u) u
    HasEigenvector (matrixOp A + E).toLinearMap μ u ∧ ‖E‖ = 1 := by
  dsimp only
  rw [perturbation]
  refine ⟨hasEigenvector_iff.mpr ⟨mem_eigenspace_iff.mpr ?_, hu₀⟩, ?_⟩
  · change matrixOp A u + matrixOp (diagonal ![Complex.I, 0]) u = μ • u
    rw [Au]
    ext i
    simp only [PiLp.add_apply, diagonal_apply_coord, PiLp.smul_apply, smul_eq_mul]
    fin_cases i <;> simp [μ, u, EuclideanSpace.single]
  · rw [l2_opNorm_toEuclideanCLM, l2_opNorm_diagonal]
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg zero_le_one).2
      intro i
      fin_cases i <;> simp
    · simpa using norm_le_pi_norm (![Complex.I, 0] : Fin 2 → ℂ) 0

-- Exact eigenpair: both the residual and the perturbation vanish.
example : let r := matrixOp A u - (1 : ℂ) • u
    r = 0 ∧ -rankOne ℂ r u = 0 := by
  dsimp only
  simp [Au]

-- For A = 0, μ = 1 and v = (3/5, 4/5), the distance to the eigenvalue 0 is 1.
-- Both residual coordinates have norm strictly less than 1, but its Euclidean norm is 1.
example : let v : V := toLp 2 ![3 / 5, 4 / 5]
    let r := matrixOp 0 v - (1 : ℂ) • v
    ‖r‖ = ‖(0 : ℂ) - 1‖ ∧ ∀ i, ‖r i‖ < ‖r‖ := by
  intro v r
  have hr : r = -v := by simp [r]
  have hv : ‖v‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    norm_num [v, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.div_re, Complex.div_im, Complex.normSq_ofNat]
  rw [hr, norm_neg, hv]
  refine ⟨by simp, ?_⟩
  intro i
  rw [PiLp.neg_apply, norm_neg, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one]
  fin_cases i <;> norm_num [v, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.div_re, Complex.div_im, Complex.normSq_ofNat]

-- Public API client: the approximation need not be the (real) Rayleigh quotient.
example : (∃ lam, HasEigenvalue (matrixOp A).toLinearMap lam ∧ ‖lam - μ‖ ≤ 1) ∧
    HasEigenvector (matrixOp A + matrixOp (diagonal ![Complex.I, 0])).toLinearMap μ u := by
  have h := hA.exists_eigenvalue_norm_sub_le_residual u hu μ
  dsimp only at h
  rw [perturbation, residual, norm_smul, norm_neg, Complex.norm_I, hu, mul_one] at h
  exact ⟨h.1, h.2.1⟩

end

end HermitianEigenvalueResidualTests
