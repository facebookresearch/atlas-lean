/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.LanczosMoments
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Two-step Lanczos exactness and its first missing moment -/

open Matrix Polynomial InnerProductSpace MathlibExt.Analysis.InnerProductSpace.Arnoldi

private abbrev A : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 2, 1; 0, 1, 0]
private abbrev H : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 2]
private noncomputable abbrev T := A.toEuclideanLin
private noncomputable abbrev e := EuclideanSpace.basisFun (Fin 3) ℝ
private noncomputable abbrev r := e 0

private lemma first : T r = e 1 := by
  ext i; fin_cases i <;> simp [T, A, r, e, EuclideanSpace.basisFun_apply, Matrix.toLpLin_apply]

private lemma kv (i : Fin 2) : krylovVec T r 2 i = e i.castSucc := by
  fin_cases i
  · change (T ^ 0) r = r; simp
  · change (T ^ 1) r = e 1; simpa only [pow_one] using first

private lemma independent : LinearIndependent ℝ (krylovVec T r 2) := by
  rw [funext kv]; exact e.orthonormal.linearIndependent.comp _ (Fin.castSucc_injective _)

private lemma compressed : hessenberg T r 2 = H := by
  have orth : Pairwise (fun i j ↦ inner ℝ (krylovVec T r 2 i) (krylovVec T r 2 j) = 0) :=
    fun i j hij ↦ by
      dsimp only; rw [kv, kv]; exact e.orthonormal.2 ((Fin.castSucc_injective _).ne hij)
  have q (i) : arnoldiVec T r 2 i = e i.castSucc := by
    simp only [arnoldiVec, gramSchmidtNormed, gramSchmidt_of_orthogonal ℝ orth, kv,
      e.orthonormal.norm_eq_one, inv_one, one_smul, RCLike.ofReal_one]
  ext i j : 1; change inner ℝ (arnoldiVec T r 2 i) (T (arnoldiVec T r 2 j)) = _
  rw [q, q, ← e.repr_apply_apply]
  fin_cases i <;> fin_cases j <;>
    simp [A, T, H, e, EuclideanSpace.basisFun_apply, Matrix.toLpLin_apply]

-- Two steps suffice for *every* cubic, although the Krylov space is only two-dimensional.
example (p : ℝ[X]) (hp : p.natDegree ≤ 3) : inner ℝ r ((aeval T p) r) = (aeval H p) 0 0 := by
  have hA : A.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  rw [← compressed]
  exact lanczos_moment_exactness T (isSymmetric_toEuclideanLin_iff.mpr hA) r
    (e.orthonormal.norm_eq_one _) independent p hp

-- The fourth moment sees the third coordinate, which the two-step compression discards.
example : inner ℝ r ((T ^ 4) r) = 6 ∧ (hessenberg T r 2 ^ 4) 0 0 = 5 := by
  rw [compressed]; constructor
  · rw [← e.repr_apply_apply]
    norm_num [T, e, r, A, pow_succ', mul_apply_eq_comp, Matrix.toLpLin_apply,
      EuclideanSpace.basisFun_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · norm_num [H, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
