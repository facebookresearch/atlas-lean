/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.PrincipalComponents

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import MathlibExt.Analysis.InnerProductSpace.KantorovichInequality

/-!
# Tests for principal components and factor least squares

The tests apply `WantedExt.Economics.principal_components_solve_factor_least_squares`
to the matrix `diag(2, 1)` at ranks one and two. They check uniqueness and the residual
formula for fixed factors, spectral attainment and the joint minimum.

Source: J. Bai, "Inferential theory for factor models of large dimensions", Econometrica
71(1):135–171 (2003), Section 2, https://doi.org/10.1111/1468-0262.00392, for the reduction
to maximizing `tr(Fᵀ X Xᵀ F)` under `Fᵀ F / T = I_r` and the principal-components solution.
-/

@[expose] public section

namespace DomainsTest.Economics.PrincipalComponents

open Matrix
open scoped Matrix.Norms.Frobenius

private def sample : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal (fun i => if i = 0 then 2 else 1)

private theorem sample_symmetric : (sample * sampleᵀ).toEuclideanLin.IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (by simpa using Matrix.isHermitian_mul_conjTranspose_self sample)

private noncomputable def vectors : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  sample_symmetric.eigenvectorBasis (by simp)

private noncomputable def eigenvalues : Fin 2 → ℝ :=
  sample_symmetric.eigenvalues (by simp)

private noncomputable def factors (r : ℕ) (hr : r ≤ 2) : Matrix (Fin 2) (Fin r) ℝ :=
  fun t j => Real.sqrt 2 * vectors (Fin.castLE hr j) t

private noncomputable def loading (r : ℕ) (F : Matrix (Fin 2) (Fin r) ℝ) :
    Matrix (Fin r) (Fin 2) ℝ := (2 : ℝ)⁻¹ • (Fᵀ * sample)

private theorem vectors_orthonormal : Orthonormal ℝ vectors :=
  (sample_symmetric.eigenvectorBasis (by simp)).orthonormal

private theorem vectors_eigen (j : Fin 2) :
    (sample * sampleᵀ).toEuclideanLin (vectors j) = eigenvalues j • vectors j :=
  MathlibExt.Analysis.InnerProductSpace.KantorovichInequality.apply_eigenvectorBasis_real
    sample_symmetric (by simp) j

private theorem rank_one_fixed (F : Matrix (Fin 2) (Fin 1) ℝ)
    (hF : Fᵀ * F = (2 : ℝ) • 1) :
    (∀ B, ‖sample - F * loading 1 F‖ ^ 2 ≤ ‖sample - F * B‖ ^ 2) ∧
    (∀ B, ‖sample - F * B‖ ^ 2 = ‖sample - F * loading 1 F‖ ^ 2 ↔
      B = loading 1 F) ∧
    ‖sample - F * loading 1 F‖ ^ 2 =
      5 - (2 : ℝ)⁻¹ * trace (Fᵀ * (sample * sampleᵀ) * F) := by
  have h := WantedExt.Economics.principal_components_solve_factor_least_squares
    2 2 1 sample (by decide) (by decide) vectors vectors_orthonormal vectors_eigen
  have ht : trace (sampleᵀ * sample) = 5 := by
    norm_num [trace, sample, Matrix.mul_apply, Fin.sum_univ_two]
  simpa only [loading, ht, Nat.cast_ofNat] using h.1 F hF

private theorem rank_one_spectral :
    (∀ F : Matrix (Fin 2) (Fin 1) ℝ, Fᵀ * F = (2 : ℝ) • 1 →
      trace (Fᵀ * (sample * sampleᵀ) * F) ≤ 2 * eigenvalues 0) ∧
    (factors 1 (by decide))ᵀ * factors 1 (by decide) = (2 : ℝ) • 1 ∧
    trace ((factors 1 (by decide))ᵀ * (sample * sampleᵀ) * factors 1 (by decide)) =
      2 * eigenvalues 0 := by
  have h := WantedExt.Economics.principal_components_solve_factor_least_squares
    2 2 1 sample (by decide) (by decide) vectors vectors_orthonormal vectors_eigen
  unfold factors eigenvalues
  simpa only [Fin.sum_univ_one, Fin.castLE_zero, Nat.cast_ofNat] using h.2.1

private theorem rank_one_joint :
    (∀ F : Matrix (Fin 2) (Fin 1) ℝ, Fᵀ * F = (2 : ℝ) • 1 → ∀ B,
      ‖sample - factors 1 (by decide) * loading 1 (factors 1 (by decide))‖ ^ 2 ≤
        ‖sample - F * B‖ ^ 2) ∧
    ‖sample - factors 1 (by decide) * loading 1 (factors 1 (by decide))‖ ^ 2 =
      5 - eigenvalues 0 := by
  have h := WantedExt.Economics.principal_components_solve_factor_least_squares
    2 2 1 sample (by decide) (by decide) vectors vectors_orthonormal vectors_eigen
  have ht : trace (sampleᵀ * sample) = 5 := by
    norm_num [trace, sample, Matrix.mul_apply, Fin.sum_univ_two]
  unfold factors loading eigenvalues
  simpa only [ht, Fin.sum_univ_one, Fin.castLE_zero,
    Nat.cast_ofNat] using h.2.2

private theorem rank_two_joint :
    (∀ F : Matrix (Fin 2) (Fin 2) ℝ, Fᵀ * F = (2 : ℝ) • 1 → ∀ B,
      ‖sample - factors 2 (by decide) * loading 2 (factors 2 (by decide))‖ ^ 2 ≤
        ‖sample - F * B‖ ^ 2) ∧
    ‖sample - factors 2 (by decide) * loading 2 (factors 2 (by decide))‖ ^ 2 =
      5 - (eigenvalues 0 + eigenvalues 1) := by
  have h := WantedExt.Economics.principal_components_solve_factor_least_squares
    2 2 2 sample (by decide) (by decide) vectors vectors_orthonormal vectors_eigen
  have ht : trace (sampleᵀ * sample) = 5 := by
    norm_num [trace, sample, Matrix.mul_apply, Fin.sum_univ_two]
  unfold factors loading eigenvalues
  simpa only [ht, Fin.sum_univ_two, Fin.castLE_refl,
    Nat.cast_ofNat] using h.2.2

private noncomputable def firstFactor : Matrix (Fin 2) (Fin 1) ℝ :=
  fun t _ => if t = 0 then Real.sqrt 2 else 0

private theorem firstFactor_normalized : firstFactorᵀ * firstFactor = (2 : ℝ) • 1 := by
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst i
  subst j
  norm_num [firstFactor, Matrix.mul_apply, Fin.sum_univ_two, ← pow_two]

private theorem firstFactor_minimum : ‖sample - firstFactor * loading 1 firstFactor‖ ^ 2 = 1 := by
  have h := (rank_one_fixed firstFactor firstFactor_normalized).2.2
  have ht : trace (firstFactorᵀ * (sample * sampleᵀ) * firstFactor) = 8 := by
    norm_num [firstFactor, sample, trace, Matrix.mul_apply, Fin.sum_univ_one,
      Fin.sum_univ_two, Matrix.diagonal_pow, ← pow_two]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [ht] at h
  calc
    _ = 5 - (2 : ℝ)⁻¹ * 8 := h
    _ = 1 := by norm_num

private theorem firstFactor_wrong_loading :
    ‖sample - firstFactor * loading 1 firstFactor‖ ^ 2 <
      ‖sample - firstFactor * (0 : Matrix (Fin 1) (Fin 2) ℝ)‖ ^ 2 := by
  have h := rank_one_fixed firstFactor firstFactor_normalized
  have hne : (0 : Matrix (Fin 1) (Fin 2) ℝ) ≠ loading 1 firstFactor := by
    intro heq
    have hentry := congrArg (fun B : Matrix (Fin 1) (Fin 2) ℝ => B 0 0) heq
    norm_num [loading, firstFactor, sample, Matrix.mul_apply, Fin.sum_univ_two] at hentry
  exact lt_of_le_of_ne (h.1 0) (fun heq => hne ((h.2.1 0).mp heq.symm))

end DomainsTest.Economics.PrincipalComponents
