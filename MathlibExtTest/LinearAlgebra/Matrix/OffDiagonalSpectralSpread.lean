/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.OffDiagonalSpectralSpread
import Mathlib.Tactic

noncomputable section
namespace OffDiagonalSpreadTest
open Matrix Matrix.OffDiagonalSpread Polynomial Finset
open MathlibExt.LinearAlgebra.Matrix.HermitianDilation
open scoped BigOperators Matrix Polynomial ComplexConjugate ComplexOrder

private abbrev spec {n} {A : Matrix (Fin n) (Fin n) ℂ} (h : A.IsHermitian) :=
  (isSymmetric_toEuclideanLin_iff.mpr h).eigenvalues finrank_euclideanSpace_fin

private lemma ev {n} {A : Matrix (Fin n) (Fin n) ℂ} (h : A.IsHermitian) (s : Fin n → ℝ)
    (anti : Antitone s) (cp : A.charpoly = ∏ i, (X - C (s i : ℂ))) : spec h = s := by
  have t := (isSymmetric_toEuclideanLin_iff.mpr h).roots_charpoly_eq_eigenvalues
    finrank_euclideanSpace_fin
  have lin : A.toEuclideanLin.charpoly = A.charpoly := by
    rw [← LinearMap.charpoly_toMatrix _ (EuclideanSpace.basisFun (Fin n) ℂ).toBasis]
    simp [toEuclideanLin_eq_toLin_orthonormal]
  rw [lin, cp, Polynomial.roots_prod _ _ (by simp [prod_ne_zero_iff,
    Polynomial.X_sub_C_ne_zero])] at t
  have hz := congrArg (Multiset.map Complex.re) t
  simp [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def] at hz
  exact List.ofFn_inj.mp (hz.symm.eq_of_sortedGE
    ((isSymmetric_toEuclideanLin_iff.mpr h).eigenvalues_antitone _).sortedGE_ofFn
    anti.sortedGE_ofFn)

private abbrev P : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![0, 4]

private abbrev B : Matrix (Fin 2) (Fin 1) ℂ := of fun i _ ↦ ![1, 0] i

private abbrev H := fromBlocks P B Bᴴ (0 : Matrix (Fin 1) (Fin 1) ℂ)

private lemma herm : H.IsHermitian := by
  apply IsHermitian.fromBlocks _ rfl isHermitian_zero
  exact isHermitian_diagonal_iff.mpr (by intro i; fin_cases i <;> simp [IsSelfAdjoint])

private abbrev pm := herm.reindex (finSumFinEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3)

private lemma strictSpec : spec pm = ![4, 1, -1] := by
  let A : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 1; 0, 4, 0; 1, 0, 0]
  have eq : reindex finSumFinEquiv finSumFinEquiv H = A := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, P, B, H, reindex_apply, finSumFinEquiv,
    diagonal, conjTranspose_apply, Fin.addCases, fromBlocks]
  apply ev
  · intro i j hij; fin_cases i <;> fin_cases j <;> norm_num at *
  · rw [eq]; simp [A, charpoly, det_fin_three, Fin.prod_univ_succ]; ring

private lemma gram_singular {k r} (M : Matrix (Fin k) (Fin r) ℂ) (s : Fin r → ℝ) (anti : Antitone s)
    (cp : (Mᴴ * M).charpoly = ∏ i, (X - C (s i : ℂ))) (i : Fin r) :
      M.toEuclideanLin.singularValues i.val = √(s i) := by
  have h := (posSemidef_conjTranspose_mul_self M).isHermitian
  have e := ev h s anti cp; let T := M.toEuclideanLin
  have lin : (Mᴴ * M).toEuclideanLin = T.adjoint ∘ₗ T := by
    rw [← M.toEuclideanLin_conjTranspose_eq_adjoint]; exact toLpLin_mul 2 2 2 ..
  rw [LinearMap.singularValues_fin _ finrank_euclideanSpace_fin]; congr 1
  have same := (T.isSymmetric_adjoint_comp_self.eigenvalues_eq_eigenvalues_iff
    finrank_euclideanSpace_fin (isSymmetric_toEuclideanLin_iff.mpr h)
      finrank_euclideanSpace_fin).mpr (congrArg LinearMap.charpoly lin.symm)
  exact congrFun (same.trans e) i

private lemma bsv : B.toEuclideanLin.singularValues 0 = 1 := by
  have g : Bᴴ * B = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j; fin_cases i; fin_cases j; norm_num [B, Matrix.mul_apply, Fin.sum_univ_two,
    conjTranspose_apply]
  have z := gram_singular B (fun _ ↦ 1) antitone_const (by rw [g, charpoly, det_unique]; simp) 0
  simpa using z

-- A nonzero rectangular block: the inequality reads 2 ≤ 5, and is strict.
example : 2 * B.toEuclideanLin.singularValues 0 < spec pm 0 - spec pm 2 := by
  rw [bsv, strictSpec]; norm_num

example : 2 * B.toEuclideanLin.singularValues 0 ≤ spec pm 0 - spec pm 2 := by
  simpa using twice_singular_sum_le P B 0 herm 1 (by decide)

-- Imaginary entry and a zero singular value: the dilation has leading sums 3,3
-- and trailing sums -3,-3. Both prefix inequalities are equalities.
private abbrev Z : Matrix (Fin 2) (Fin 2) ℂ := !![0, 3 * Complex.I; 0, 0]

private abbrev zh := (isHermitian_dilation Z).reindex (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)

private lemma vals (i : Fin 2) : Z.toEuclideanLin.singularValues i.val = ![3, 0] i := by
  have g : Zᴴ * Z = diagonal (![0, 9] : Fin 2 → ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Z, Matrix.mul_apply, Fin.sum_univ_two,
      conjTranspose_apply, diagonal, map_ofNat,
      Complex.I_mul_I]; linear_combination - 9 * Complex.I_mul_I
  have e := gram_singular Z (![9, 0] : Fin 2 → ℝ) (by intro a b ab; fin_cases a <;> fin_cases b <;>
    norm_num at *) (by rw [g, charpoly_diagonal]; simp [Fin.prod_univ_two, mul_comm]) i
  rw [e]; fin_cases i <;> norm_num

example : spec zh 0 - spec zh 3 = 6 ∧ spec zh 0 + spec zh 1 - (spec zh 3 + spec zh 2) = 6 := by
  have e₁ := dilation_spread_eq Z 1 (by decide); have e₂ := dilation_spread_eq Z 2 (by decide)
  have v₀ := vals 0; have v₁ := vals 1
  change Z.toEuclideanLin.singularValues 0 = 3 at v₀
  change Z.toEuclideanLin.singularValues 1 = 0 at v₁
  constructor
  · norm_num [v₀] at e₁; exact e₁
  · norm_num [Fin.sum_univ_two, v₀, v₁] at e₂; exact e₂

end OffDiagonalSpreadTest

end
