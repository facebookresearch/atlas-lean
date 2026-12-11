/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.SchurCohn
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Polynomial Matrix Complex
open scoped ComplexOrder

-- Transport to an explicit size so that the entries can be checked without depending on
-- how the degree of a concrete polynomial reduces.
private lemma at_size (p : ℂ[X]) {n : ℕ} (hn : p.natDegree = n) :
    let e := finCongr hn.symm
    let T (a : ℕ → ℂ) := (lowerToeplitz a).submatrix (Fin.val : Fin n → ℕ) (Fin.val : Fin n → ℕ)
    let F := T fun k ↦ star (p.coeff (n - k))
    let G := T p.coeff
    p.schurCohnMatrix.submatrix e e = F * Fᴴ - G * Gᴴ := by
  subst n; rfl

-- The nonmonic polynomial (2z-i)² has a repeated root. Conjugating the wrong coefficient
-- column reverses the imaginary off-diagonals; normalizing to monic changes the scale.
example :
    let p : ℂ[X] := C 4 * X ^ 2 - C (4 * I) * X - 1
    ∃ h : p.natDegree = 2,
      p.schurCohnMatrix.submatrix (finCongr h.symm) (finCongr h.symm) =
        !![15, -12 * I; 12 * I, 15] ∧ ∀ z, p.IsRoot z → ‖z‖ < 1 := by
  intro p
  have h : p.natDegree = 2 := by dsimp [p]; compute_degree!
  let e := finCongr h.symm
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![15, -12 * I; 12 * I, 15]
  have eq : p.schurCohnMatrix.submatrix e e = M := by
    rw [at_size p h]; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [M, Matrix.mul_apply, Matrix.sub_apply, conjTranspose_apply, submatrix_apply,
        Fin.sum_univ_two, lowerToeplitz, p, coeff_sub, coeff_C_mul, coeff_X_pow,
        coeff_C_mul_X, coeff_one, map_ofNat, Complex.I_mul_I] <;> ring_nf
  have psd : M.PosDef := by
    let v : Fin 2 → ℂ := ![1, I]
    have rep : M = (3 : Matrix (Fin 2) (Fin 2) ℂ) + (12 : ℂ) • vecMulVec v (star v) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, Pi.star_apply]
      fin_cases i <;> fin_cases j <;> norm_num [M, v, ofNat_apply, Complex.I_mul_I]
    rw [rep]; exact (PosDef.ofNat 3).add_posSemidef
      ((posSemidef_vecMulVec_self_star v).smul (show (0 : ℂ) ≤ 12 by norm_num))
  have back := psd.submatrix (e := e.symm) e.symm.injective
  rw [← eq, submatrix_submatrix] at back
  refine ⟨h, eq, (schurCohnMatrix_posDef_iff p (by intro z; simp [z] at h)).mp ?_⟩
  simpa only [e.self_comp_symm, submatrix_id_id] using back

-- A unit-circle zero is not accepted as strictly stable.
example : ¬ (X - C I : ℂ[X]).schurCohnMatrix.PosDef := by
  rw [schurCohnMatrix_posDef_iff _ (X_sub_C_ne_zero _)]
  intro h; have bad := h I (by simp [IsRoot]); simp at bad

-- Reciprocal roots 1/2 and 2 give a second failure mode with no root on the unit circle:
-- the two Toeplitz factors agree, so the form is semidefinite but not definite.
example :
    let p : ℂ[X] := X ^ 2 - C (5 / 2) * X + 1
    p.schurCohnMatrix = 0 ∧ ¬ p.schurCohnMatrix.PosDef := by
  intro p
  have h : p.natDegree = 2 := by dsimp [p]; compute_degree!
  let e := finCongr h.symm
  have zero : p.schurCohnMatrix.submatrix e e = 0 := by
    rw [at_size p h]; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Matrix.sub_apply, conjTranspose_apply, submatrix_apply,
        Fin.sum_univ_two, lowerToeplitz, p, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow,
        coeff_C_mul_X, coeff_one, coeff_X, map_ofNat]
  constructor
  · ext i j; obtain ⟨i, rfl⟩ := e.surjective i; obtain ⟨j, rfl⟩ := e.surjective j
    exact congrFun (congrFun zero i) j
  · rw [schurCohnMatrix_posDef_iff _ (by intro z; simp [z] at h)]
    intro stable
    have bad := stable 2 (by norm_num [p, IsRoot])
    norm_num at bad
