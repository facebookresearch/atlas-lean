/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.DivisionRing.RegularRepresentation
import Mathlib.Analysis.Quaternion
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# A degree-two quaternion regular representation

The standard embedding of complex numbers in real quaternions gives a right
complex module. Right multiplication of j by i has k-coordinate -1, while left
multiplication has k-coordinate 1. The stock real dimensions 2 and 4 construct
the right complex basis and the two-by-two regular matrix of left multiplication
by j. That matrix squares to negative identity, has rank 2, and satisfies the
public rank-divisibility theorem.
-/

noncomputable section

open scoped Quaternion

namespace QuaternionRegularRepresentationSmoke

private abbrev coefficientEmbedding := Quaternion.ofComplex

private def quaternionJ : ℍ := ⟨0, 0, 1, 0⟩

private theorem complexDegree : Module.finrank ℝ ℂ = 2 :=
  Complex.finrank_real_complex

private theorem quaternionDegree : Module.finrank ℝ ℍ = 2 ^ 2 := by
  rw [Quaternion.finrank_eq_four]
  norm_num

private def rightBasis :
    letI := coefficientEmbedding.toRingHom.rightModule
    Module.Basis (Fin 2) ℂ ℍ :=
  coefficientEmbedding.rightSubfieldBasis (d := 2) (by decide)
    complexDegree quaternionDegree

private def quaternionMatrix : Matrix (Fin 1) (Fin 1) ℍ := fun _ _ => quaternionJ

private def regular :
    Matrix (Fin 1) (Fin 1) ℍ →+* Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ :=
  Matrix.regularRepresentation coefficientEmbedding (d := 2) (by decide)
    complexDegree quaternionDegree

private theorem quaternionJ_sq : quaternionJ * quaternionJ = -(1 : ℍ) := by
  apply Quaternion.ext <;>
    norm_num [quaternionJ, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul]

private theorem quaternionMatrix_sq :
    quaternionMatrix * quaternionMatrix = -(1 : Matrix (Fin 1) (Fin 1) ℍ) := by
  apply Matrix.ext
  intro i j
  have hij : i = j := Subsingleton.elim i j
  subst j
  simpa [quaternionMatrix, Matrix.mul_apply] using quaternionJ_sq

private theorem quaternionMatrix_isUnit : IsUnit quaternionMatrix := by
  refine ⟨{
    val := quaternionMatrix
    inv := -quaternionMatrix
    val_inv := ?_
    inv_val := ?_
  }, rfl⟩
  · rw [mul_neg, quaternionMatrix_sq, neg_neg]
  · rw [neg_mul, quaternionMatrix_sq, neg_neg]

-- The actual right coefficient action differs from left quaternion multiplication.
example :
    letI := coefficientEmbedding.toRingHom.rightModule
    (Complex.I • quaternionJ).imK = -1 ∧
      (coefficientEmbedding Complex.I * quaternionJ).imK = 1 := by
  letI := coefficientEmbedding.toRingHom.rightModule
  have hI : coefficientEmbedding Complex.I = Quaternion.coeComplex Complex.I :=
    congrFun Quaternion.coe_ofComplex Complex.I
  constructor
  · change (quaternionJ * coefficientEmbedding Complex.I).imK = -1
    rw [hI]
    norm_num [quaternionJ, Quaternion.coeComplex, Quaternion.imK_mul]
  · rw [hI]
    norm_num [quaternionJ, Quaternion.coeComplex, Quaternion.imK_mul]

-- The public dimension-based constructor produces an actual two-element right basis.
example :
    letI := coefficientEmbedding.toRingHom.rightModule
    Module.finrank ℂ ℍ = 2 := by
  letI := coefficientEmbedding.toRingHom.rightModule
  letI : FiniteDimensional ℂ ℍ := rightBasis.finiteDimensional_of_finite
  simpa using Module.finrank_eq_card_basis rightBasis

-- The constructed regular matrix retains the nontrivial square relation of j.
example :
    regular quaternionMatrix * regular quaternionMatrix =
      -(1 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ) := by
  have h := congrArg regular quaternionMatrix_sq
  rw [map_mul, map_neg, map_one] at h
  exact h

-- This degree-two regular matrix has full rank and exercises the divisibility API.
example : (regular quaternionMatrix).rank = 2 ∧
    2 ∣ (regular quaternionMatrix).rank := by
  constructor
  · have hu : IsUnit (regular quaternionMatrix) :=
      quaternionMatrix_isUnit.map regular
    simpa using Matrix.rank_of_isUnit (regular quaternionMatrix) hu
  · exact Matrix.dvd_rank_regularRepresentation coefficientEmbedding (d := 2)
      (by decide) complexDegree quaternionDegree quaternionMatrix

end QuaternionRegularRepresentationSmoke
