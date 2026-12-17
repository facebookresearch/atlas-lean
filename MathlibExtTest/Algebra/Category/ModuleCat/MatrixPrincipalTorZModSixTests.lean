/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.MatrixPrincipalPresentation
import Mathlib.Data.ZMod.Basic
meta import Mathlib.Tactic

/-!
# Original matrix coefficients and their principal Tor images over `ℤ/6`

The polynomial matrix ring has noncommuting elementary matrices and zero
divisors. Its actual regular scalars `X·I` and `X²·I` give the two
presentations. The original matrix coefficient `E21` maps to `E11` under
the first-derived quotient map, although tensoring the same quotient map
gives zero. The nonzero coefficient `3·E21` and its image have order two.

Right multiplication by `2·I` and `3·I` gives actual linear coefficient
maps. Their actions on the canonical Tor classes are computed from those
original coefficients and the native coefficient-map naturality law.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits ModuleCat.RegularElement

namespace MathlibExtTest.MatrixPrincipalTorZModSix

abbrev k := ZMod 6
abbrev R := MatrixPolynomial.polynomialRing k
abbrev N := MatrixPolynomial.coefficientModule k
abbrev a := MatrixPolynomial.firstScalar k
abbrev b := MatrixPolynomial.secondScalar k
abbrev r := MatrixPolynomial.firstParameter k
abbrev s := MatrixPolynomial.middleParameter k
abbrev q := MatrixPolynomial.quotientMap k
abbrev F := rightTensorGroup.{0, 0} R N

def torsionCoefficient : N := Matrix.single 1 0 3
def torsionImageCoefficient : N := Matrix.single 0 0 3

def coefficientTwo : N ⟶ N :=
  MatrixPolynomial.rightMultiplyCoefficient k (Matrix.diagonal fun _ => 2)

def coefficientThree : N ⟶ N :=
  MatrixPolynomial.rightMultiplyCoefficient k (Matrix.diagonal fun _ => 3)

/-- The raw coefficient is nonzero before entering any derived group. -/
theorem torsionCoefficient_ne_zero : torsionCoefficient ≠ 0 := by
  intro h
  have he := congrArg (fun A : N => A 1 0) h
  exact (by decide : (3 : k) ≠ 0) (by simpa [torsionCoefficient] using he)

theorem torsionImageCoefficient_ne_zero : torsionImageCoefficient ≠ 0 := by
  intro h
  have he := congrArg (fun A : N => A 0 0) h
  exact (by decide : (3 : k) ≠ 0) (by simpa [torsionImageCoefficient] using he)

theorem torsionCoefficient_two_nsmul : (2 : ℕ) • torsionCoefficient = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [torsionCoefficient, Matrix.single, Matrix.of_apply, nsmul_eq_mul]

theorem firstParameter_torsion : r • torsionCoefficient = torsionImageCoefficient := by
  change MatrixPolynomial.evaluateZero k r * Matrix.single 1 0 (3 : k) =
    Matrix.single 0 0 (3 : k)
  rw [MatrixPolynomial.evaluateZero_firstParameter, Matrix.single_mul_single_same, one_mul]

theorem coefficientTwo_kills : coefficientTwo torsionCoefficient = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [coefficientTwo, MatrixPolynomial.rightMultiplyCoefficient,
      torsionCoefficient, Matrix.mul_diagonal, Matrix.single, Matrix.of_apply]

theorem coefficientThree_fixes : coefficientThree torsionCoefficient = torsionCoefficient := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [coefficientThree, MatrixPolynomial.rightMultiplyCoefficient,
      torsionCoefficient, Matrix.mul_diagonal, Matrix.single, Matrix.of_apply]

def torsionClassA : (F.leftDerived 1).obj (quotient.{0, 0} R a) :=
  principalRightTorOneClass R N a (MatrixPolynomial.firstScalar_leftRegular k)
    torsionCoefficient (MatrixPolynomial.firstScalar_smul k _)

def torsionClassB : (F.leftDerived 1).obj (quotient.{0, 0} R b) :=
  principalRightTorOneClass R N b (MatrixPolynomial.secondScalar_leftRegular k)
    torsionImageCoefficient (MatrixPolynomial.secondScalar_smul k _)

theorem torsionClassA_ne_zero : torsionClassA ≠ 0 :=
  principalRightTorOneClass_ne_zero R N a (MatrixPolynomial.firstScalar_leftRegular k)
    torsionCoefficient (MatrixPolynomial.firstScalar_smul k _) torsionCoefficient_ne_zero

theorem torsionClassB_ne_zero : torsionClassB ≠ 0 :=
  principalRightTorOneClass_ne_zero R N b (MatrixPolynomial.secondScalar_leftRegular k)
    torsionImageCoefficient (MatrixPolynomial.secondScalar_smul k _) torsionImageCoefficient_ne_zero

theorem torsionClassA_two_nsmul : (2 : ℕ) • torsionClassA = 0 := by
  apply (AddCommGrpCat.mono_iff_injective
    (principalRightTorOneIso R N a (MatrixPolynomial.firstScalar_leftRegular k)).hom).1
    (by infer_instance)
  simp only [map_nsmul, map_zero, torsionClassA, principalRightTorOneClass_read]
  apply Subtype.ext
  exact torsionCoefficient_two_nsmul

/-- The same original order-two coefficient has a nonzero first-derived quotient image. -/
theorem torsionClassA_map : (F.leftDerived 1).map q torsionClassA = torsionClassB := by
  simpa only [torsionClassA, torsionClassB, MatrixPolynomial.quotientMap,
    firstParameter_torsion] using
    principalRightTorOneClass_presentation.{0, 0} R N a b r s
      (MatrixPolynomial.firstScalar_leftRegular k) (MatrixPolynomial.secondScalar_leftRegular k)
      (MatrixPolynomial.presentationRelation k) torsionCoefficient
      (MatrixPolynomial.firstScalar_smul k _)

theorem coefficientTwo_torsionClass :
    (NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor R).flip.map coefficientTwo)
      1).app (quotient.{0, 0} R a) torsionClassA = 0 := by
  simpa only [torsionClassA, coefficientTwo_kills, principalRightTorOneClass_zero] using
    principalRightTorOneClass_coefficient R N a (MatrixPolynomial.firstScalar_leftRegular k)
      torsionCoefficient (MatrixPolynomial.firstScalar_smul k _) coefficientTwo

theorem coefficientThree_torsionClass :
    (NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor R).flip.map coefficientThree)
      1).app (quotient.{0, 0} R a) torsionClassA = torsionClassA := by
  simpa only [torsionClassA, coefficientThree_fixes] using
    principalRightTorOneClass_coefficient R N a (MatrixPolynomial.firstScalar_leftRegular k)
      torsionCoefficient (MatrixPolynomial.firstScalar_smul k _) coefficientThree

example : (Matrix.single 0 1 (1 : k) * Matrix.single 1 0 (1 : k) :
    MatrixPolynomial.constantRing k) ≠ Matrix.single 1 0 (1 : k) * Matrix.single 0 1 (1 : k) :=
  MatrixPolynomial.elementary_products_distinct k

example : F.map q = 0 ∧ (F.leftDerived 1).map q ≠ 0 :=
  ⟨MatrixPolynomial.tensor_quotientMap_zero k, MatrixPolynomial.firstDerived_quotientMap_ne_zero k⟩

example : (F.leftDerived 1).map q (MatrixPolynomial.originalTorClass k) ≠ 0 := by
  rw [MatrixPolynomial.originalTorClass_map]
  exact MatrixPolynomial.imageTorClass_ne_zero k

example : (F.leftDerived 1).map q torsionClassA ≠ 0 := by
  rw [torsionClassA_map]
  exact torsionClassB_ne_zero

example : (F.leftDerived 1).map q ≠ 0 ∧ ¬ Mono ((F.leftDerived 1).map q) :=
  ⟨MatrixPolynomial.firstDerived_quotientMap_ne_zero k,
    MatrixPolynomial.firstDerived_quotientMap_not_mono k⟩

/-- Predicting the degree-one map by the middle scalar gives the wrong actual class. -/
example : (F.leftDerived 1).map q (MatrixPolynomial.originalTorClass k) ≠
    principalRightTorOneClass R N b (MatrixPolynomial.secondScalar_leftRegular k)
      (s • MatrixPolynomial.originalCoefficient k) (MatrixPolynomial.secondScalar_smul k _) := by
  rw [MatrixPolynomial.middleParameter_smul, principalRightTorOneClass_zero]
  rw [MatrixPolynomial.originalTorClass_map]
  exact MatrixPolynomial.imageTorClass_ne_zero k

example : torsionCoefficient ≠ 0 ∧ coefficientTwo torsionCoefficient = 0 :=
  ⟨torsionCoefficient_ne_zero, coefficientTwo_kills⟩

example : torsionClassA ≠ 0 ∧ (2 : ℕ) • torsionClassA = 0 :=
  ⟨torsionClassA_ne_zero, torsionClassA_two_nsmul⟩

example : torsionClassA ≠ 0 ∧
    (NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor R).flip.map coefficientTwo)
      1).app (quotient.{0, 0} R a) torsionClassA = 0 :=
  ⟨torsionClassA_ne_zero, coefficientTwo_torsionClass⟩

example : ¬ Mono
    ((NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor R).flip.map coefficientTwo)
      1).app (quotient.{0, 0} R a)) := by
  intro h
  have hi := (AddCommGrpCat.mono_iff_injective _).1 h
  exact torsionClassA_ne_zero (hi (by simpa only [map_zero] using coefficientTwo_torsionClass))

example :
    (NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor R).flip.map coefficientThree)
      1).app (quotient.{0, 0} R a) torsionClassA = torsionClassA :=
  coefficientThree_torsionClass

example : (F.leftDerived 1).map q ≫
    (NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor R).flip.map coefficientTwo)
      1).app (quotient.{0, 0} R b) =
    (NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor R).flip.map coefficientTwo)
      1).app (quotient.{0, 0} R a) ≫ (F.leftDerived 1).map q :=
  (principalRightTorPresentationMap_coefficient R N a b r s
    (MatrixPolynomial.presentationRelation k) coefficientTwo).symm

end MathlibExtTest.MatrixPrincipalTorZModSix
