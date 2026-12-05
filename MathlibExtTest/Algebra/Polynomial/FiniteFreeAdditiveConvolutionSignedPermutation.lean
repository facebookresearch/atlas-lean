/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.FiniteFreeAdditiveConvolutionSignedPermutation
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.NormNum

open Finset Matrix Polynomial
open scoped Matrix

example (A B : Matrix (Fin 0) (Fin 0) ℂ) :
    (finiteFreeAdditiveConvolution 0 A.charpoly B.charpoly).coeff 0 = 1 := by
  rw [finiteFreeAdditiveConvolution_charpoly_coeff_signedPerm A B 0]
  simp [Matrix.charpoly_isEmpty]

example (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (finiteFreeAdditiveConvolution 2 A.charpoly B.charpoly).coeff 3 = 0 := by
  rw [finiteFreeAdditiveConvolution_charpoly_coeff_signedPerm A B 3]
  have h (M : Matrix (Fin 2) (Fin 2) ℂ) : M.charpoly.coeff 3 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by simp)
  simp [h]

private def exchange : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

private def sign (b : Bool) : ℂ := if b then 1 else -1

private lemma exchange_signed_det (b : Fin 2 → Bool) (p : Equiv.Perm (Fin 2)) :
    let Q := Matrix.diagonal (fun i ↦ sign (b i)) * p.permMatrix ℂ
    (exchange + Q * exchange * Qᴴ).charpoly.coeff 0 = -(1 + sign (b 0) * sign (b 1)) ^ 2 := by
  dsimp only
  have hd : (Matrix.diagonal (fun i ↦ sign (b i)))ᴴ = Matrix.diagonal (fun i ↦ sign (b i)) := by
    ext i j
    by_cases h : i = j
    · subst j
      cases hs : b i <;> simp [sign, hs]
    · simp [Matrix.diagonal, h, Ne.symm h]
  have hp : p.permMatrix ℂ * exchange * (p⁻¹).permMatrix ℂ = exchange := by
    rw [Equiv.Perm.permMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
      PEquiv.mul_toMatrix_toPEquiv]
    ext i j
    change exchange (p i) (p j) = exchange i j
    simp [exchange]
  rw [Matrix.conjTranspose_mul, hd, Matrix.conjTranspose_permMatrix]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc (Matrix.diagonal _), Matrix.mul_assoc (Matrix.diagonal _), hp]
  have hdet (M : Matrix (Fin 2) (Fin 2) ℂ) : M.charpoly.coeff 0 = M.det := by
    simpa using M.det_eq_sign_charpoly_coeff.symm
  rw [hdet, Matrix.det_fin_two]
  simp [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, exchange, mul_comm, pow_two]

private def twoSigns : (Fin 2 → Bool) ≃ Bool × Bool where
  toFun b := (b 0, b 1)
  invFun b := fun i ↦ if i = 0 then b.1 else b.2
  left_inv b := by
    funext i
    revert i
    rw [Fin.forall_fin_two]
    simp
  right_inv b := by simp

-- Without the diagonal sign average, the constant term would be -4, not -2.
example : (finiteFreeAdditiveConvolution 2 exchange.charpoly exchange.charpoly).coeff 0 = -2 := by
  rw [finiteFreeAdditiveConvolution_charpoly_coeff_signedPerm exchange exchange 0]
  change (∑ s : (Fin 2 → Bool) × Equiv.Perm (Fin 2),
    let Q := Matrix.diagonal (fun i ↦ sign (s.1 i)) * s.2.permMatrix ℂ
    (exchange + Q * exchange * Qᴴ).charpoly.coeff 0) / _ = _
  simp_rw [exchange_signed_det]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
    Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Nat.factorial_two, Fintype.card_fun,
    Fintype.card_bool]
  have hs : (∑ b : Fin 2 → Bool, -(1 + sign (b 0) * sign (b 1)) ^ 2) = (-8 : ℂ) := by
    rw [← Equiv.sum_comp twoSigns.symm (fun b ↦ -(1 + sign (b 0) * sign (b 1)) ^ 2),
      Fintype.sum_prod_type]
    norm_num [Fintype.sum_bool, twoSigns, sign]
  rw [hs]
  norm_num
