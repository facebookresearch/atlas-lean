/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.DivisionRing.RegularRepresentation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-! Concrete right actions and nonidentity regular matrices. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open scoped BigOperators Matrix
open Module

namespace RegularRepresentationSmoke

private def conjugateCoordinates : ℂ →+* (Fin 2 → ℂ) where
  toFun z := ![z, star z]
  map_zero' := by ext k; fin_cases k <;> simp
  map_one' := by ext k; fin_cases k <;> simp
  map_add' z w := by ext k; fin_cases k <;> simp
  map_mul' z w := by ext k; fin_cases k <;> simp [mul_comm]

private def conjugateDiagonal : ℂ →+* Matrix (Fin 2) (Fin 2) ℂ :=
  (Matrix.diagonalRingHom (Fin 2) ℂ).comp conjugateCoordinates

private theorem conjugateDiagonal_I :
    conjugateDiagonal Complex.I = Matrix.diagonal ![Complex.I, -Complex.I] := by
  change Matrix.diagonal ![Complex.I, star Complex.I] = _
  simp [Complex.star_def]

private def upperCorner : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

-- The noncentral coefficient embedding makes the side of multiplication observable.
example :
    letI := conjugateDiagonal.rightModule
    (Complex.I • upperCorner) 0 1 = -Complex.I ∧
      (conjugateDiagonal Complex.I * upperCorner) 0 1 = Complex.I := by
  letI := conjugateDiagonal.rightModule
  constructor
  · rw [RingHom.rightModule_smul, conjugateDiagonal_I, Matrix.mul_diagonal]
    simp [upperCorner]
  · rw [conjugateDiagonal_I, Matrix.diagonal_mul]
    simp [upperCorner]

private abbrev realEmbedding : ℝ →+* ℂ := Complex.ofRealHom

-- Keep the stock basis data, and prove linearity for the actual right-action factory.
private def rightComplexCoordinates :
    letI := realEmbedding.rightModule
    ℂ ≃ₗ[ℝ] (Fin 2 → ℝ) := by
  let e := Complex.basisOneI.equivFun
  letI := realEmbedding.rightModule
  refine { e.toAddEquiv with map_smul' := ?_ }
  intro r z
  change e (z * (r : ℂ)) = r • e z
  simpa only [Complex.real_smul, mul_comm] using e.map_smul r z

private def realRightBasis :
    letI := realEmbedding.rightModule
    Basis (Fin 2) ℝ ℂ := by
  letI := realEmbedding.rightModule
  exact Basis.ofEquivFun rightComplexCoordinates

section RealCoordinates

local instance : Module ℝ ℂ := realEmbedding.rightModule

private theorem realRightBasis_coordinates (z : ℂ) :
    realRightBasis.equivFun z = ![z.re, z.im] := by
  rw [realRightBasis, Basis.equivFun_ofEquivFun]
  rfl

private theorem realRightBasis_apply (k : Fin 2) :
    realRightBasis k = Complex.basisOneI k := by
  change (Basis.ofEquivFun rightComplexCoordinates) k = _
  rw [Basis.coe_ofEquivFun]
  change Complex.basisOneI.equivFun.symm (Pi.single k 1) = Complex.basisOneI k
  apply Complex.basisOneI.equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  funext j
  simp [Basis.equivFun_self, Pi.single_apply, eq_comm]

private def complexTuple : Fin 2 → ℂ := ![1 + 2 * Complex.I, 3 - 4 * Complex.I]

private def coordinateTuple : Fin 2 × Fin 2 → ℝ :=
  fun p => !![1, 2; 3, -4] p.1 p.2

private theorem tuple_coordinates :
    realEmbedding.rightCoordinates realRightBasis (Fin 2) complexTuple = coordinateTuple := by
  funext p
  rcases p with ⟨i, k⟩
  fin_cases i <;> fin_cases k <;>
    norm_num [RingHom.rightCoordinates_apply, realRightBasis_coordinates, complexTuple,
      coordinateTuple, Complex.mul_re, Complex.mul_im]

-- Both directions use independent, nonsymmetric real and imaginary coordinates.
example :
    realEmbedding.rightCoordinates realRightBasis (Fin 2) complexTuple = coordinateTuple ∧
      (realEmbedding.rightCoordinates realRightBasis (Fin 2)).symm coordinateTuple =
        complexTuple := by
  constructor
  · exact tuple_coordinates
  · rw [← tuple_coordinates, LinearEquiv.symm_apply_apply]

private def complexMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; 2, 0]

example :
    Matrix.leftRegular realEmbedding complexMatrix complexTuple =
      ![4 + 3 * Complex.I, 2 + 4 * Complex.I] := by
  rw [Matrix.leftRegular_apply]
  funext i
  fin_cases i <;> apply Complex.ext <;>
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, complexMatrix, complexTuple,
      Complex.mul_re, Complex.mul_im]

-- Right multiplication by i rotates each real/imaginary coordinate pair.
example :
    letI := realEmbedding.rightCoordinateModule realRightBasis (Fin 2)
    (MulOpposite.op Complex.I • coordinateTuple) (0, 0) = -2 ∧
      (MulOpposite.op Complex.I • coordinateTuple) (0, 1) = 1 ∧
      (MulOpposite.op Complex.I • coordinateTuple) (1, 0) = 4 ∧
      (MulOpposite.op Complex.I • coordinateTuple) (1, 1) = 3 := by
  letI := realEmbedding.rightCoordinateModule realRightBasis (Fin 2)
  have haction : MulOpposite.op Complex.I • coordinateTuple =
      realEmbedding.rightCoordinates realRightBasis (Fin 2)
        (fun i => complexTuple i * Complex.I) := by
    rw [← tuple_coordinates, RingHom.rightCoordinateModule_smul,
      LinearEquiv.symm_apply_apply]
    rfl
  rw [haction]
  norm_num [RingHom.rightCoordinates_apply, realRightBasis_coordinates, complexTuple,
    Complex.mul_re, Complex.mul_im]

example :
    Matrix.regularRepresentationWithBasis realEmbedding realRightBasis complexMatrix
        (0, 0) (1, 1) = -1 ∧
      Matrix.regularRepresentationWithBasis realEmbedding realRightBasis complexMatrix
        (0, 1) (1, 0) = 1 ∧
      Matrix.regularRepresentationWithBasis realEmbedding realRightBasis complexMatrix
        (1, 0) (0, 0) = 2 ∧
      Matrix.regularRepresentationWithBasis realEmbedding realRightBasis complexMatrix
        (1, 1) (0, 1) = 2 := by
  norm_num [Matrix.regularRepresentationWithBasis_apply, realRightBasis_coordinates,
    realRightBasis_apply, Complex.coe_basisOneI, complexMatrix,
    Complex.mul_re, Complex.mul_im]

-- The imaginary basis vector in the second tuple slot maps to minus the first real vector.
example :
    Matrix.regularRepresentationWithBasis realEmbedding realRightBasis complexMatrix *ᵥ
        Pi.single (1, 1) 1 = Pi.single (0, 0) (-1) := by
  simp only [Matrix.mulVec_single, mul_one]
  funext p
  rcases p with ⟨i, k⟩
  fin_cases i <;> fin_cases k <;>
    norm_num [Matrix.regularRepresentationWithBasis_apply, realRightBasis_coordinates,
      realRightBasis_apply, Complex.coe_basisOneI, complexMatrix, Pi.single_apply,
      Complex.mul_re, Complex.mul_im]

example :
    realEmbedding.rightCoordinates realRightBasis (Fin 0) (0 : Fin 0 → ℂ) = 0 := by
  exact map_zero _

end RealCoordinates

private def dimensionBasis :
    letI := (RingHom.id ℂ).rightModule
    Basis (Fin 1) ℂ ℂ :=
  (AlgHom.id ℂ ℂ).rightSubfieldBasis (d := 1) (by decide) (by simp) (by simp)

private def dimensionRepresentation :
    Matrix (Fin 2) (Fin 2) ℂ →+* Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ :=
  Matrix.regularRepresentation (AlgHom.id ℂ ℂ) (d := 1)
    (by decide) (by simp) (by simp)

private theorem dimensionRepresentation_entry
    (A : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    dimensionRepresentation A (i, 0) (j, 0) = A i j := by
  letI := (RingHom.id ℂ).rightModule
  let b := dimensionBasis
  change Matrix.regularRepresentationWithBasis (RingHom.id ℂ) b A (i, 0) (j, 0) = _
  rw [Matrix.regularRepresentationWithBasis_apply]
  have hmul : A i j * b 0 = A i j • b 0 := by
    change A i j * b 0 = b 0 * A i j
    exact mul_comm _ _
  rw [hmul, map_smul]
  simp [Basis.equivFun_self]

-- The dimensions are proved from the stock field; no chosen-basis certificate is an input.
example :
    letI := (RingHom.id ℂ).rightModule
    dimensionBasis.equivFun (dimensionBasis 0) 0 = 1 ∧ dimensionBasis 0 ≠ 0 := by
  letI := (RingHom.id ℂ).rightModule
  constructor
  · simp [Basis.equivFun_self]
  · exact dimensionBasis.ne_zero 0

example :
    dimensionRepresentation complexMatrix =
      fun p q => complexMatrix p.1 q.1 := by
  funext p q
  rcases p with ⟨i, k⟩
  rcases q with ⟨j, l⟩
  fin_cases k
  fin_cases l
  exact dimensionRepresentation_entry complexMatrix i j

end RegularRepresentationSmoke
