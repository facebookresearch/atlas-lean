/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ControlTheory.Realization.RationalTransferMatrix
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Matrix Polynomial ControlTheory.RatMatrix
open scoped Matrix Polynomial

private def A : Matrix (Fin 2) (Fin 2) ℚ := !![2, 0; 0, 3]
private def B : Matrix (Fin 2) (Fin 1) ℚ := !![1; 0]
private def C₀ : Matrix (Fin 1) (Fin 2) ℚ := !![1, 0]
private def D : Matrix (Fin 1) (Fin 1) ℚ := !![3]

private def T : (Matrix (Fin 2) (Fin 2) ℚ)ˣ where
  val := !![1, 1; 1, 2]
  inv := !![2, -1; -1, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]

private def A' : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; -2, 4]
private def B' : Matrix (Fin 2) (Fin 1) ℚ := !![1; 1]
private def C' : Matrix (Fin 1) (Fin 2) ℚ := !![2, -1]

private theorem changeA : (T : Matrix (Fin 2) (Fin 2) ℚ) * A * (↑T⁻¹ : Matrix (Fin 2) (Fin 2) ℚ)
      = A' := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A, A', T, Matrix.mul_apply, Fin.sum_univ_two]

private theorem changeB : (T : Matrix (Fin 2) (Fin 2) ℚ) * B = B' := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [B, B', T, Matrix.mul_apply, Fin.sum_univ_two]

private theorem changeC : C₀ * (↑T⁻¹ : Matrix (Fin 2) (Fin 2) ℚ) = C' := by
  ext i j
  fin_cases i
  fin_cases j <;> norm_num [C₀, C', T, Matrix.mul_apply, Fin.sum_univ_two]

private theorem original_denominator : A.charpoly = (X - C 2) * (X - C 3) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp [A, Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne]

private theorem changed_denominator : A'.charpoly = (X - C 2) * (X - C 3) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp [A', Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, map_ofNat]
  ring

private theorem transfer_value_of
    (M : Matrix (Fin 2) (Fin 2) ℚ) (b : Matrix (Fin 2) (Fin 1) ℚ) (c : Matrix (Fin 1) (Fin 2) ℚ)
    (hχ : M.charpoly = (X - C 2) * (X - C 3))
    (hN : (c.map Polynomial.C * M.charmatrix.adjugate * b.map Polynomial.C) 0 0 = X - C 3) :
    rationalTransferMatrix M b c D 0 0 =
      RatFunc.C (3 : ℚ) + 1 / algebraMap ℚ[X] (RatFunc ℚ) (X - C 2) := by
  have hx (z : ℚ) : algebraMap ℚ[X] (RatFunc ℚ) (X - C z) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero z)
  have h := rationalTransferMatrix_apply_mul_charpoly M b c D 0 0
  rw [hχ, hN] at h
  change _ * _ = algebraMap ℚ[X] (RatFunc ℚ) ((X - C 3) + C 3 * ((X - C 2) * (X - C 3))) at h
  rw [map_mul] at h
  apply mul_right_cancel₀ (mul_ne_zero (hx 2) (hx 3))
  rw [h]
  simp only [map_add, map_mul, RatFunc.algebraMap_C]
  rw [add_mul, ← mul_assoc (1 / _) _ _, div_mul_cancel₀ _ (hx 2)]
  ac_rfl

private theorem original_transfer : rationalTransferMatrix A B C₀ D 0 0 =
    RatFunc.C (3 : ℚ) + 1 / algebraMap ℚ[X] (RatFunc ℚ) (X - C 2) := by
  apply transfer_value_of A B C₀ original_denominator
  simp [A, B, C₀, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne]

private theorem changed_transfer : rationalTransferMatrix A' B' C' D 0 0 =
    RatFunc.C (3 : ℚ) + 1 / algebraMap ℚ[X] (RatFunc ℚ) (X - C 2) := by
  apply transfer_value_of A' B' C' changed_denominator
  simp [A', B', C', Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, map_ofNat]
  ring

-- Both computations give the reduced expression, using neither the similarity theorem nor its
-- evaluation clause. In particular the factor X - 3 can cancel although 3 is not a regular point.
example : rationalTransferMatrix
    ((T : Matrix (Fin 2) (Fin 2) ℚ) * A * (↑T⁻¹ : Matrix (Fin 2) (Fin 2) ℚ))
    ((T : Matrix (Fin 2) (Fin 2) ℚ) * B) (C₀ * (↑T⁻¹ : Matrix (Fin 2) (Fin 2) ℚ)) D =
      rationalTransferMatrix A B C₀ D := by
  rw [changeA, changeB, changeC]
  ext i j
  fin_cases i
  fin_cases j
  exact changed_transfer.trans original_transfer.symm

private theorem eval_reduced (s : ℚ) (hs : s ≠ 2) :
    RatFunc.eval (RingHom.id ℚ) s
      (RatFunc.C (3 : ℚ) + 1 / algebraMap ℚ[X] (RatFunc ℚ) (X - C 2)) =
      3 + 1 / (s - 2) := by
  classical
  let q : ℚ[X] := X - C 2
  let f : RatFunc ℚ := 1 / algebraMap ℚ[X] (RatFunc ℚ) q
  have hq : q.eval s ≠ 0 := by simpa [q] using sub_ne_zero.mpr hs
  have hf : f = algebraMap ℚ[X] (RatFunc ℚ) 1 / algebraMap ℚ[X] (RatFunc ℚ) q := by
    simp [f]
  have hreg : f.denom.eval₂ (RingHom.id ℚ) s ≠ 0 := by
    rw [Polynomial.eval₂_id]
    exact fun h => hq (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero
      (hf ▸ RatFunc.denom_div_dvd 1 q : f.denom ∣ q) h)
  have hfval : RatFunc.eval (RingHom.id ℚ) s f = 1 / q.eval s := by
    apply (eq_div_iff hq).2
    have h := RatFunc.eval_mul (RingHom.id ℚ) s (y := algebraMap ℚ[X] (RatFunc ℚ) q) hreg
      (by simpa only [RatFunc.denom_algebraMap, Polynomial.eval₂_one] using (one_ne_zero : (1 : ℚ) ≠ 0))
    rw [show f * algebraMap ℚ[X] (RatFunc ℚ) q = 1 from
      div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero 2)),
      RatFunc.eval_one] at h
    simpa only [RatFunc.eval_algebraMap, Algebra.algebraMap_self, RingHom.id_apply,
      Polynomial.eval₂_id] using h.symm
  change RatFunc.eval (RingHom.id ℚ) s (RatFunc.C (3 : ℚ) + f) = _
  rw [RatFunc.eval_add (RingHom.id ℚ) s (x := RatFunc.C (3 : ℚ))
    (by simpa only [RatFunc.denom_C, Polynomial.eval₂_one] using (one_ne_zero : (1 : ℚ) ≠ 0)) hreg,
    RatFunc.eval_C, RingHom.id_apply, hfval]
  simp [q]

example : RatFunc.eval (RingHom.id ℚ) 0 (rationalTransferMatrix A B C₀ D 0 0) = 5 / 2 := by
  rw [original_transfer, eval_reduced _ (by norm_num)]
  norm_num

example : RatFunc.eval (RingHom.id ℚ) 4 (rationalTransferMatrix A' B' C' D 0 0) = 7 / 2 := by
  rw [changed_transfer, eval_reduced _ (by norm_num)]
  norm_num

example : A.charpoly.eval 3 = 0 ∧
    RatFunc.eval (RingHom.id ℚ) 3 (rationalTransferMatrix A B C₀ D 0 0) = 4 := by
  constructor
  · simp [original_denominator]
  · rw [original_transfer, eval_reduced _ (by norm_num)]
    norm_num

-- The resolvent formulas at zero give the same value, by direct matrix calculation.
example : ((C₀ * (Matrix.scalar (Fin 2) (0 : ℚ) - A)⁻¹ * B + D) 0 0) = 5 / 2 ∧
    ((C' * (Matrix.scalar (Fin 2) (0 : ℚ) - A')⁻¹ * B' + D) 0 0) = 5 / 2 := by
  constructor <;> norm_num [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two,
    Matrix.det_fin_two, Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Fin.sum_univ_two,
    Matrix.smul_apply, Matrix.scalar_apply, Matrix.diagonal_apply, A, B, C₀, A', B', C', D]

-- The first two strictly proper moments are 1 and 2 in each set of coordinates.
example : (C₀ * A ^ (0 : ℕ) * B) 0 0 = 1 ∧ (C' * A' ^ (0 : ℕ) * B') 0 0 = 1 ∧
    (C₀ * A ^ (1 : ℕ) * B) 0 0 = 2 ∧ (C' * A' ^ (1 : ℕ) * B') 0 0 = 2 := by
  norm_num [A, B, C₀, A', B', C', Matrix.mul_apply, Fin.sum_univ_two]

-- Client: apply the public similarity clause to this change of state coordinates.
example : rationalTransferMatrix A' B' C' D = rationalTransferMatrix A B C₀ D ∧
    C' * A' ^ (1 : ℕ) * B' = C₀ * A ^ (1 : ℕ) * B := by
  obtain ⟨_, hTransfer, _, hMarkov⟩ := (rationalTransferMatrix_spec A B C₀ D).2.2.2 T
  simpa only [changeA, changeB, changeC] using And.intro hTransfer (hMarkov 1)

-- Zero states: the determinant is 1, all dynamic terms vanish, and two outputs remain.
example (s : ℚ) :
    (rationalTransferMatrix (0 : Matrix (Fin 0) (Fin 0) ℚ) (0 : Matrix (Fin 0) (Fin 1) ℚ)
      (0 : Matrix (Fin 2) (Fin 0) ℚ) !![7; -2]).map (RatFunc.eval (RingHom.id ℚ) s) =
        !![7; -2] := by
  let d : Matrix (Fin 2) (Fin 1) ℚ := !![7; -2]
  change (rationalTransferMatrix (0 : Matrix (Fin 0) (Fin 0) ℚ) 0 0 d).map _ = d
  ext i j
  have h : rationalTransferMatrix (0 : Matrix (Fin 0) (Fin 0) ℚ) 0 0 d i j =
      RatFunc.C (d i j) := by
    simpa [Matrix.mul_apply] using
      rationalTransferMatrix_apply_mul_charpoly (0 : Matrix (Fin 0) (Fin 0) ℚ) 0 0 d i j
  rw [Matrix.map_apply, h, RatFunc.eval_C, RingHom.id_apply]

-- Client: project the regular-point clause of the public theorem at a concrete regular point.
example : (rationalTransferMatrix A B C₀ D).map (RatFunc.eval (RingHom.id ℚ) 0) =
    C₀ * (Matrix.scalar (Fin 2) (0 : ℚ) - A)⁻¹ * B + D := by
  apply (rationalTransferMatrix_spec A B C₀ D).2.2.1
  norm_num [A, Matrix.det_fin_two, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.sub_apply]
