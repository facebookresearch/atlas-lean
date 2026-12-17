/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.PrincipalTorPresentationNaturality
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Coeff

/-!
# A noncommutative matrix-polynomial presentation

The polynomial matrix ring acts on constant matrices by evaluation at
zero. The scalars `a = X·I` and `b = X²·I` are left-regular, even when the
coefficient ring has zero divisors. The presentation parameters
`r = E12` and `s = X·E12` satisfy `s * a = b * r`.

The original coefficient `E21` is annihilated by both presentation
scalars. Its degree-one image is `E11`, whereas the middle scalar acts
by zero. This uses the regular module of the constant matrix ring and
native entrywise evaluation, without choosing a vector-space basis or
inferring a Tor class merely from nonflatness.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat.RegularElement.MatrixPolynomial

universe u

variable (k : Type u) [CommRing k]

abbrev polynomialRing := Matrix (Fin 2) (Fin 2) (Polynomial k)
abbrev constantRing := Matrix (Fin 2) (Fin 2) k

def firstScalar : polynomialRing k := Matrix.diagonal fun _ => Polynomial.X
def secondScalar : polynomialRing k := Matrix.diagonal fun _ => Polynomial.X ^ 2
def firstParameter : polynomialRing k := Matrix.single 0 1 1
def middleParameter : polynomialRing k := Matrix.single 0 1 Polynomial.X

/-- Native entrywise polynomial evaluation supplies the coefficient action. -/
def evaluateZero : polynomialRing k →+* constantRing k :=
  (Polynomial.evalRingHom (0 : k)).mapMatrix

/-- Constant matrices with their actual restricted regular left-module structure. -/
def coefficientModule : ModuleCat.{u} (polynomialRing k) :=
  letI restrictedModule : Module (polynomialRing k) (constantRing k) :=
    Module.compHom (constantRing k) (evaluateZero k)
  ModuleCat.of (polynomialRing k) (constantRing k)

def originalCoefficient : coefficientModule k := Matrix.single 1 0 1
def imageCoefficient : coefficientModule k := Matrix.single 0 0 1

/-- Right multiplication is linear for the original restricted left matrix action. -/
def rightMultiplyCoefficient (C : constantRing k) : coefficientModule k ⟶ coefficientModule k :=
  ModuleCat.ofHom
    { toFun := fun x => x * C
      map_add' := fun x y => add_mul x y C
      map_smul' := fun r x => by
        change (evaluateZero k r * x) * C = evaluateZero k r * (x * C)
        exact mul_assoc _ _ _ }

@[simp]
theorem rightMultiplyCoefficient_apply (C : constantRing k) (x : coefficientModule k) :
    rightMultiplyCoefficient k C x = x * C := rfl

/-- Multiplication by `X` shifts every entry's coefficients and is injective. -/
theorem firstScalar_leftRegular : IsLeftRegular (firstScalar k) := by
  intro A B h
  apply Matrix.ext
  intro i j
  apply Polynomial.ext
  intro n
  have he := congrArg (fun P : polynomialRing k => (P i j).coeff (n + 1)) h
  simpa only [firstScalar, Matrix.diagonal_mul, Polynomial.coeff_X_mul] using he

theorem secondScalar_eq_square : secondScalar k = firstScalar k * firstScalar k := by
  simp only [secondScalar, firstScalar, Matrix.diagonal_mul_diagonal, pow_two]

/-- The second presentation remains regular over arbitrary coefficient rings. -/
theorem secondScalar_leftRegular : IsLeftRegular (secondScalar k) := by
  intro A B h
  apply firstScalar_leftRegular k
  apply firstScalar_leftRegular k
  simpa only [secondScalar_eq_square, mul_assoc] using h

/-- The two different elementary-matrix parameters form the actual presentation square. -/
theorem presentationRelation :
    middleParameter k * firstScalar k = secondScalar k * firstParameter k := by
  ext i j
  simp only [middleParameter, firstScalar, secondScalar, firstParameter,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.single, Matrix.of_apply]
  split_ifs <;> simp [pow_two]

@[simp]
theorem evaluateZero_firstScalar : evaluateZero k (firstScalar k) = 0 := by
  ext i j
  simp [evaluateZero, firstScalar, Matrix.diagonal_apply, Matrix.map_apply]

@[simp]
theorem evaluateZero_secondScalar : evaluateZero k (secondScalar k) = 0 := by
  rw [secondScalar_eq_square, map_mul, evaluateZero_firstScalar, zero_mul]

@[simp]
theorem evaluateZero_firstParameter :
    evaluateZero k (firstParameter k) = Matrix.single 0 1 (1 : k) := by
  simp [evaluateZero, firstParameter]

@[simp]
theorem evaluateZero_middleParameter : evaluateZero k (middleParameter k) = 0 := by
  simp [evaluateZero, middleParameter]

theorem firstScalar_smul (x : coefficientModule k) : firstScalar k • x = 0 := by
  change evaluateZero k (firstScalar k) * x = 0
  rw [evaluateZero_firstScalar, zero_mul]

theorem secondScalar_smul (x : coefficientModule k) : secondScalar k • x = 0 := by
  change evaluateZero k (secondScalar k) * x = 0
  rw [evaluateZero_secondScalar, zero_mul]

theorem middleParameter_smul (x : coefficientModule k) : middleParameter k • x = 0 := by
  change evaluateZero k (middleParameter k) * x = 0
  rw [evaluateZero_middleParameter, zero_mul]

/-- The degree-one parameter has a concrete nonzero image before taking any derived reader. -/
theorem firstParameter_original :
    firstParameter k • originalCoefficient k = imageCoefficient k := by
  change evaluateZero k (firstParameter k) * Matrix.single 1 0 (1 : k) =
    Matrix.single 0 0 (1 : k)
  rw [evaluateZero_firstParameter, Matrix.single_mul_single_same, one_mul]

/-- The same degree-one parameter kills a different original nonzero matrix coefficient. -/
theorem firstParameter_image_zero : firstParameter k • imageCoefficient k = 0 := by
  change evaluateZero k (firstParameter k) * Matrix.single 0 0 (1 : k) = 0
  rw [evaluateZero_firstParameter]
  exact Matrix.single_mul_single_of_ne (1 : k) 0 1 0 (by decide) 1

variable [Nontrivial k]

theorem originalCoefficient_ne_zero : originalCoefficient k ≠ 0 := by
  intro h
  have he := congrArg (fun A : coefficientModule k => A 1 0) h
  exact one_ne_zero (by simpa [originalCoefficient] using he)

theorem imageCoefficient_ne_zero : imageCoefficient k ≠ 0 := by
  intro h
  have he := congrArg (fun A : coefficientModule k => A 0 0) h
  exact one_ne_zero (by simpa [imageCoefficient] using he)

/-- The matrix coefficient action is genuinely noncommutative. -/
theorem elementary_products_distinct :
    (Matrix.single 0 1 (1 : k) * Matrix.single 1 0 (1 : k) : constantRing k) ≠
      Matrix.single 1 0 (1 : k) * Matrix.single 0 1 (1 : k) := by
  rw [Matrix.single_mul_single_same, Matrix.single_mul_single_same, one_mul]
  intro h
  have he := congrArg (fun A : constantRing k => A 0 0) h
  exact one_ne_zero (by simpa [Matrix.single] using he)

/-- The original nonzero coefficient gives the existing canonical first-derived class. -/
def originalTorClass :
    ((rightTensorGroup.{u, 0} (polynomialRing k) (coefficientModule k)).leftDerived 1).obj
      (quotient.{u, 0} (polynomialRing k) (firstScalar k)) :=
  principalRightTorOneClass (polynomialRing k) (coefficientModule k) (firstScalar k)
    (firstScalar_leftRegular k) (originalCoefficient k) (firstScalar_smul k _)

def imageTorClass :
    ((rightTensorGroup.{u, 0} (polynomialRing k) (coefficientModule k)).leftDerived 1).obj
      (quotient.{u, 0} (polynomialRing k) (secondScalar k)) :=
  principalRightTorOneClass (polynomialRing k) (coefficientModule k) (secondScalar k)
    (secondScalar_leftRegular k) (imageCoefficient k) (secondScalar_smul k _)

def quotientMap :
    quotient.{u, 0} (polynomialRing k) (firstScalar k) ⟶
      quotient.{u, 0} (polynomialRing k) (secondScalar k) :=
  principalQuotientMap (polynomialRing k) (firstScalar k) (secondScalar k)
    (firstParameter k) (middleParameter k) (presentationRelation k)

theorem originalTorClass_ne_zero : originalTorClass k ≠ 0 :=
  principalRightTorOneClass_ne_zero (polynomialRing k) (coefficientModule k) (firstScalar k)
    (firstScalar_leftRegular k) (originalCoefficient k) (firstScalar_smul k _)
    (originalCoefficient_ne_zero k)

theorem imageTorClass_ne_zero : imageTorClass k ≠ 0 :=
  principalRightTorOneClass_ne_zero (polynomialRing k) (coefficientModule k) (secondScalar k)
    (secondScalar_leftRegular k) (imageCoefficient k) (secondScalar_smul k _)
    (imageCoefficient_ne_zero k)

/-- The original quotient map has the earned nonzero degree-one image. -/
theorem originalTorClass_map :
    ((rightTensorGroup.{u, 0} (polynomialRing k) (coefficientModule k)).leftDerived 1).map
        (quotientMap k) (originalTorClass k) = imageTorClass k := by
  simpa only [quotientMap, originalTorClass, imageTorClass, firstParameter_original] using
    principalRightTorOneClass_presentation.{u, 0} (polynomialRing k) (coefficientModule k)
      (firstScalar k) (secondScalar k) (firstParameter k) (middleParameter k)
      (firstScalar_leftRegular k) (secondScalar_leftRegular k) (presentationRelation k)
      (originalCoefficient k) (firstScalar_smul k _)

theorem firstDerived_quotientMap_ne_zero :
    ((rightTensorGroup.{u, 0} (polynomialRing k) (coefficientModule k)).leftDerived 1).map
      (quotientMap k) ≠ 0 := by
  intro h
  have he := originalTorClass_map k
  rw [h] at he
  change 0 = imageTorClass k at he
  exact imageTorClass_ne_zero k he.symm

/-- A second original coefficient proves that the nonzero derived quotient map is not monic. -/
theorem firstDerived_quotientMap_not_mono :
    ¬ Mono (((rightTensorGroup.{u, 0} (polynomialRing k) (coefficientModule k)).leftDerived 1).map
      (quotientMap k)) := by
  intro h
  have hi := (AddCommGrpCat.mono_iff_injective _).1 h
  have hz :
      ((rightTensorGroup.{u, 0} (polynomialRing k) (coefficientModule k)).leftDerived 1).map
        (quotientMap k)
          (principalRightTorOneClass (polynomialRing k) (coefficientModule k) (firstScalar k)
            (firstScalar_leftRegular k) (imageCoefficient k) (firstScalar_smul k _)) = 0 := by
    simpa only [quotientMap, firstParameter_image_zero, principalRightTorOneClass_zero] using
      principalRightTorOneClass_presentation.{u, 0} (polynomialRing k) (coefficientModule k)
        (firstScalar k) (secondScalar k) (firstParameter k) (middleParameter k)
        (firstScalar_leftRegular k) (secondScalar_leftRegular k) (presentationRelation k)
        (imageCoefficient k) (firstScalar_smul k _)
  have hn := principalRightTorOneClass_ne_zero (polynomialRing k) (coefficientModule k)
    (firstScalar k) (firstScalar_leftRegular k) (imageCoefficient k) (firstScalar_smul k _)
    (imageCoefficient_ne_zero k)
  exact hn (hi (by simpa only [map_zero] using hz))

/-- Tensoring the same quotient map gives zero, although its first-derived map is nonzero. -/
theorem tensor_quotientMap_zero :
    (rightTensorGroup.{u, 0} (polynomialRing k) (coefficientModule k)).map (quotientMap k) = 0 :=
  principalRightTensorPresentationMap_zero (polynomialRing k) (coefficientModule k)
    (firstScalar k) (secondScalar k) (firstParameter k) (middleParameter k)
    (presentationRelation k) (middleParameter_smul k)

end ModuleCat.RegularElement.MatrixPolynomial
