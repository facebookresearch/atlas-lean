/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.HermitianPencil
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.HermitianPencil

private abbrev M := Matrix (Fin 2) (Fin 2) ℂ
private abbrev D (a : Fin 2 → ℝ) : M := diagonal fun i ↦ (a i : ℂ)
private abbrev DiagPair (H K : M) := ∃ (S : Mˣ) (a b : Fin 2 → ℝ),
  star S.val * H * S.val = D a ∧ star S.val * K * S.val = D b

-- An invertible Hermitian form of signature (1,1).
private def H : M := !![0, 1; 1, 0]
private lemma herm : H.IsHermitian := by
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [H, conjTranspose_apply]
private lemma product : H * H = 1 := by
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
    simp [H, Matrix.mul_apply, Fin.sum_univ_two]
private lemma unitH : IsUnit H := isUnit_iff_exists_inv.mpr ⟨H, product⟩
private lemma invH : H⁻¹ = H := by
  calc H⁻¹ = H⁻¹ * (H * H) := by rw [product, mul_one]
       _ = H := H.nonsing_inv_mul_cancel_left H (H.isUnit_iff_isUnit_det.mp unitH)

-- Repeated eigenvalue and singular second form: the entire normalized pencil is zero.
example : DiagPair H 0 := by
  apply (isHermitian_congr_realDiagonal_iff herm isHermitian_zero unitH).mpr
  exact ⟨1, fun _ ↦ 0, by simp⟩

-- The positive second form need not commute with the indefinite first form. The normalized
-- matrix has eigenvectors (2,1) and (-2,1) with real eigenvalues 2 and -2.
example : let K := D ![1, 4]; H * K ≠ K * H ∧ DiagPair H K := by
  intro K
  have hk : K.IsHermitian := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [K, D, conjTranspose_apply]
  constructor
  · intro h; have e := congrFun (congrFun h 0) 1
    norm_num [K, H, D, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two] at e
  · apply (isHermitian_congr_realDiagonal_iff herm hk unitH).mpr
    let P : M := !![2, -2; 1, 1]
    have u : IsUnit P := P.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (by
      norm_num [P, Matrix.det_fin_two]))
    refine ⟨u.unit, ![2, -2], ?_⟩
    have he : (H⁻¹ * K) * P = P * D ![2, -2] := by
      rw [invH]; apply Matrix.ext; intro i j
      simp only [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;>
        norm_num [K, H, P, D]
    rw [Matrix.mul_assoc, IsUnit.unit_spec, he]
    exact Units.inv_mul_cancel_left u.unit _

private lemma square_in_basis {P : Mˣ} {T : M} {d : Fin 2 → ℝ}
    (h : (↑P⁻¹ : M) * T * P.val = D d) : D (fun i ↦ d i ^ 2) = ↑P⁻¹ * T ^ 2 * P.val := by
  have e := congrArg (fun X : M ↦ X * X) h.symm
  simpa only [D, diagonal_mul_diagonal, sq, Complex.ofReal_mul, Matrix.mul_assoc,
    Units.mul_inv_cancel_left] using e

-- The normalized matrix is a quarter-turn: it squares to -I, ruling out real diagonal entries.
example : ¬ DiagPair H (D ![1, -1]) := by
  let K := D ![1, -1]
  have hk : K.IsHermitian := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [K, D, conjTranspose_apply]
  intro e
  obtain ⟨P, d, h⟩ := (isHermitian_congr_realDiagonal_iff herm hk unitH).mp e
  have ht : (H⁻¹ * K) ^ 2 = -1 := by
    rw [invH, sq]; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
      norm_num [H, K, D, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul_diagonal]
  have h₂ := square_in_basis h
  rw [ht] at h₂
  have g := congrFun (congrFun h₂ 0) 0
  have bad : d 0 ^ 2 = -1 := by
    exact_mod_cast (show ((d 0 : ℂ) ^ 2) = -1 by simpa [D] using g)
  nlinarith [sq_nonneg (d 0)]

-- A real spectrum does not suffice either: the normalized matrix is a nonzero square-zero shift.
example : ¬ DiagPair H (D ![0, 1]) := by
  let K := D ![0, 1]
  have hk : K.IsHermitian := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [K, D, conjTranspose_apply]
  intro e
  obtain ⟨P, d, h⟩ := (isHermitian_congr_realDiagonal_iff herm hk unitH).mp e
  have ht : (H⁻¹ * K) ^ 2 = 0 := by
    rw [invH, sq]; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
      simp [H, K, D, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul_diagonal]
  have h₂ := square_in_basis h
  rw [ht, mul_zero, Matrix.zero_mul] at h₂
  have zero (i) : d i = 0 := by
    have g := congrFun (congrFun h₂ i) i
    simpa [D] using g
  have z : H⁻¹ * K = 0 := by
    have := congrArg (fun X : M ↦ P.val * X * (↑P⁻¹ : M)) h
    simpa [zero, D, Matrix.mul_assoc] using this
  rw [invH] at z
  have g := congrFun (congrFun z 0) 1
  norm_num [H, K, D, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul_diagonal] at g

end MathlibExtTest.LinearAlgebra.Matrix.HermitianPencil
