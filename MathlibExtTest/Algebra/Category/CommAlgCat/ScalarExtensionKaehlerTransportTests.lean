/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.Tactic.NormNum
import MathlibExt.Algebra.Category.CommAlgCat.ScalarExtensionAdjunction
import MathlibExt.RingTheory.Kaehler.CoefficientPushout

/-!
# Polynomial scalar extension and Kähler coefficient values

The algebra map from integer polynomials to the rationals is specified independently by
X ↦ 2. Its actual scalar-extension adjunct is evaluated at 1 ⊗ X and 3 ⊗ X. For the
polynomial pushout ℤ[X] → ℚ[X], evaluation at zero supplies the coefficient algebras. A
native derivation reading the coefficient of X detects the transported nonunit tensor
3 ⊗ (2 ⊗ dX) as 6 through each public differential map.
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct Polynomial

namespace MathlibExtTest.ScalarExtensionKaehlerTransport

private abbrev P := Polynomial ℤ
private abbrev Q := Polynomial ℚ
private abbrev f : ℤ →+* ℚ := algebraMap ℤ ℚ

namespace AdjunctionValue

private abbrev A : CommAlgCat.{0} ℤ := CommAlgCat.of ℤ P
private abbrev B : CommAlgCat.{0} ℚ := CommAlgCat.of ℚ ℚ
private abbrev restrictedB := (CommAlgCat.restrictScalars f).obj B

local instance restrictedRationalMul : HMul ℚ restrictedB ℚ :=
  inferInstanceAs (HMul ℚ ℚ ℚ)

private def evaluateTwo : A ⟶ restrictedB where
  hom' :=
    { toRingHom := Polynomial.eval₂RingHom f (2 : ℚ)
      commutes' := by
        intro z
        change Polynomial.eval₂ f (2 : ℚ) (Polynomial.C z) = f z
        exact Polynomial.eval₂_C _ _ }

private lemma evaluateTwo_X : evaluateTwo.hom (Polynomial.X : P) = (2 : ℚ) :=
  Polynomial.eval₂_X _ _

private lemma independent_nonunit_value :
    (3 : ℚ) * (evaluateTwo.hom (Polynomial.X : P) : ℚ) = 6 := by
  rw [evaluateTwo_X]
  change (3 : ℚ) * (2 : ℚ) = (6 : ℚ)
  norm_num

private abbrev actualAdjunct : (CommAlgCat.extendScalars.{0, 0, 0} f).obj A ⟶ B :=
  ((CommAlgCat.extendRestrictScalarsAdj.{0, 0, 0} f).homEquiv A B).symm evaluateTwo

private lemma actualAdjunct_tmul (q : ℚ) (p : P) :
    letI : Algebra ℤ ℚ := f.toAlgebra
    actualAdjunct.hom (q ⊗ₜ[ℤ] p) = q * (evaluateTwo.hom p : ℚ) := by
  letI : Algebra ℤ ℚ := f.toAlgebra
  change ((CommAlgCat.extendRestrictScalarsCounit f).app B).hom
      (((CommAlgCat.extendScalars f).map evaluateTwo).hom (q ⊗ₜ[ℤ] p)) = _
  have hm := CommAlgCat.extendScalars_map_tmul f evaluateTwo q p
  have hc := CommAlgCat.extendRestrictScalarsCounit_tmul f B q (evaluateTwo.hom p)
  change ((CommAlgCat.extendRestrictScalarsCounit f).app B).hom
      (q ⊗ₜ[ℤ] (evaluateTwo.hom p : ℚ)) = q * (evaluateTwo.hom p : ℚ) at hc
  exact (congrArg ((CommAlgCat.extendRestrictScalarsCounit f).app B).hom hm).trans hc

example : evaluateTwo.hom (Polynomial.X : P) = (2 : ℚ) := evaluateTwo_X

example :
    letI : Algebra ℤ ℚ := f.toAlgebra
    actualAdjunct.hom ((1 : ℚ) ⊗ₜ[ℤ] (Polynomial.X : P)) = 2 := by
  letI : Algebra ℤ ℚ := f.toAlgebra
  rw [actualAdjunct_tmul, evaluateTwo_X]
  change (1 : ℚ) * (2 : ℚ) = (2 : ℚ)
  norm_num

example :
    letI : Algebra ℤ ℚ := f.toAlgebra
    actualAdjunct.hom ((3 : ℚ) ⊗ₜ[ℤ] (Polynomial.X : P)) = 6 := by
  letI : Algebra ℤ ℚ := f.toAlgebra
  rw [actualAdjunct_tmul]
  exact independent_nonunit_value

example :
    letI : Algebra ℤ ℚ := f.toAlgebra
    actualAdjunct.hom ((3 : ℚ) ⊗ₜ[ℤ] (Polynomial.X : P)) ≠ 0 ∧
      actualAdjunct.hom ((3 : ℚ) ⊗ₜ[ℤ] (Polynomial.X : P)) ≠ 3 := by
  letI : Algebra ℤ ℚ := f.toAlgebra
  rw [actualAdjunct_tmul, evaluateTwo_X]
  change (3 : ℚ) * (2 : ℚ) ≠ (0 : ℚ) ∧ (3 : ℚ) * (2 : ℚ) ≠ (3 : ℚ)
  norm_num

end AdjunctionValue

namespace CoefficientValue

local instance rationalAlgebra : Algebra ℤ ℚ := f.toAlgebra
local instance rationalModule : Module ℤ ℚ := Algebra.toModule

private abbrev evaluateZ : P →+* ℤ := Polynomial.evalRingHom 0
private abbrev evaluateQ : Q →+* ℚ := Polynomial.evalRingHom 0
private abbrev evaluatePToQ : P →+* ℚ := f.comp evaluateZ

local instance : Algebra P ℤ := evaluateZ.toAlgebra
local instance : Algebra Q ℚ := evaluateQ.toAlgebra
local instance : Algebra P ℚ := evaluatePToQ.toAlgebra
local instance : Algebra P Q := Polynomial.algebra ℤ ℚ

local instance polynomialGroundTower : IsScalarTower ℤ P Q := by
  apply IsScalarTower.of_algebraMap_eq'
  apply RingHom.ext
  intro z
  change Polynomial.C (f z) = algebraMap P Q (Polynomial.C z)
  rw [Polynomial.algebraMap_def]
  exact (Polynomial.map_C (f := f)).symm

local instance : IsScalarTower ℤ P ℤ := by
  apply IsScalarTower.of_algebraMap_eq'
  ext z
  change z = (Polynomial.C z).eval 0
  simp only [Polynomial.eval_C]

local instance : IsScalarTower ℚ Q ℚ := by
  apply IsScalarTower.of_algebraMap_eq'
  ext q
  change q = (Polynomial.C q).eval 0
  simp only [Polynomial.eval_C]

local instance : IsScalarTower ℤ Q ℚ := by
  apply IsScalarTower.of_algebraMap_eq'
  ext z
  change (z : ℚ) = (Polynomial.C (z : ℚ)).eval 0
  simp only [Polynomial.eval_C]

local instance : IsScalarTower P ℤ ℚ :=
  IsScalarTower.of_algebraMap_eq' rfl

local instance : IsScalarTower P Q ℚ := by
  apply IsScalarTower.of_algebraMap_eq'
  apply RingHom.ext
  intro p
  change ((p.eval 0 : ℤ) : ℚ) = (p.map f).eval 0
  rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero]
  exact (Polynomial.coeff_map f 0).symm

private def coefficientDerivativeZ : Derivation ℤ P ℤ :=
  Polynomial.mkDerivation ℤ (1 : ℤ)

private def coefficientDerivativeQ : Derivation ℚ Q ℚ :=
  Polynomial.mkDerivation ℚ (1 : ℚ)

private lemma coefficientDerivativeQ_reads_X (p : Q) :
    coefficientDerivativeQ p = p.coeff 1 := by
  change (Polynomial.derivative p).eval 0 * (1 : ℚ) = p.coeff 1
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
  simp only [Nat.cast_zero, zero_add, mul_one]

private abbrev readZ : KaehlerDifferential.Coefficient ℤ P ℤ →ₗ[ℤ] ℤ :=
  coefficientDerivativeZ.liftKaehlerDifferential.liftBaseChange ℤ

private abbrev readQ : KaehlerDifferential.Coefficient ℚ Q ℚ →ₗ[ℚ] ℚ :=
  coefficientDerivativeQ.liftKaehlerDifferential.liftBaseChange ℚ

private lemma readQ_tmul_D (q : ℚ) (p : Q) :
    readQ (q ⊗ₜ[Q] KaehlerDifferential.D ℚ Q p) = q * p.coeff 1 := by
  rw [LinearMap.liftBaseChange_tmul, Derivation.liftKaehlerDifferential_comp_D]
  rw [coefficientDerivativeQ_reads_X]
  rfl

private abbrev sourcePoint : KaehlerDifferential.Coefficient ℤ P ℤ :=
  (2 : ℤ) ⊗ₜ[P] KaehlerDifferential.D ℤ P (Polynomial.X : P)

private abbrev inputPoint : ℚ ⊗[ℤ] KaehlerDifferential.Coefficient ℤ P ℤ :=
  (3 : ℚ) ⊗ₜ[ℤ] sourcePoint

private abbrev expectedTarget : KaehlerDifferential.Coefficient ℚ Q ℚ :=
  (6 : ℚ) ⊗ₜ[Q] KaehlerDifferential.D ℚ Q (Polynomial.X : Q)

private lemma independent_target_value : readQ expectedTarget = 6 := by
  rw [readQ_tmul_D]
  simp only [Polynomial.coeff_X_one, mul_one]

private abbrev square : KaehlerDifferential.CoefficientRingSquare ℤ ℚ P Q ℤ ℚ :=
  KaehlerDifferential.coefficientPushoutRingSquare ℤ ℚ P Q ℤ ℚ

private lemma algebraMap_X : algebraMap P Q (Polynomial.X : P) = (Polynomial.X : Q) := by
  rw [Polynomial.algebraMap_def]
  exact Polynomial.map_X _

private lemma square_map_value :
    readQ (KaehlerDifferential.coefficientMapOfRingSquare square sourcePoint) = 2 := by
  rw [KaehlerDifferential.coefficientMapOfRingSquare_tmul_D]
  change readQ ((2 : ℚ) ⊗ₜ[Q] KaehlerDifferential.D ℚ Q
    (algebraMap P Q (Polynomial.X : P))) = 2
  rw [algebraMap_X, readQ_tmul_D]
  simp only [Polynomial.coeff_X_one, mul_one]

private lemma scalar_square_value :
    readQ (KaehlerDifferential.coefficientBaseChangeMapOfRingSquareOfAlgebra
      ℤ ℚ P Q ℤ ℚ square rfl inputPoint) = 6 := by
  have hmap : KaehlerDifferential.coefficientBaseChangeMapOfRingSquareOfAlgebra
      ℤ ℚ P Q ℤ ℚ square rfl inputPoint =
      ((3 : ℚ) * square.coefficient (2 : ℤ)) ⊗ₜ[Q]
        KaehlerDifferential.D ℚ Q (square.algebra (Polynomial.X : P)) :=
    KaehlerDifferential.coefficientBaseChangeMapOfRingSquareOfAlgebra_tmul_D
      ℤ ℚ P Q ℤ ℚ square rfl (3 : ℚ) (2 : ℤ) (Polynomial.X : P)
  calc
    _ = readQ (((3 : ℚ) * square.coefficient (2 : ℤ)) ⊗ₜ[Q]
        KaehlerDifferential.D ℚ Q (square.algebra (Polynomial.X : P))) :=
      congrArg readQ hmap
    _ = 6 := by
      change readQ ((3 * (2 : ℚ)) ⊗ₜ[Q] KaehlerDifferential.D ℚ Q
        (algebraMap P Q (Polynomial.X : P))) = 6
      rw [algebraMap_X, readQ_tmul_D]
      simp only [Polynomial.coeff_X_one, mul_one]
      norm_num

private lemma raw_scalar_square_value :
    letI : Algebra ℤ ℚ := square.coefficient.toAlgebra
    readQ (KaehlerDifferential.coefficientBaseChangeMapOfRingSquare square
      ((3 : ℚ) ⊗ₜ[ℤ] sourcePoint)) = 6 := by
  letI : Algebra ℤ ℚ := square.coefficient.toAlgebra
  rw [KaehlerDifferential.coefficientBaseChangeMapOfRingSquare_tmul_D]
  change readQ ((3 * (2 : ℚ)) ⊗ₜ[Q] KaehlerDifferential.D ℚ Q
    (algebraMap P Q (Polynomial.X : P))) = 6
  rw [algebraMap_X, readQ_tmul_D]
  simp only [Polynomial.coeff_X_one, mul_one]
  norm_num

private lemma pushout_value :
    readQ (KaehlerDifferential.coefficientPushoutEquiv ℤ ℚ P Q ℤ ℚ inputPoint) = 6 := by
  have hmap : KaehlerDifferential.coefficientPushoutEquiv ℤ ℚ P Q ℤ ℚ inputPoint =
      ((3 : ℚ) * algebraMap ℤ ℚ (2 : ℤ)) ⊗ₜ[Q]
        KaehlerDifferential.D ℚ Q (algebraMap P Q (Polynomial.X : P)) :=
    KaehlerDifferential.coefficientPushoutEquiv_tmul_D
      ℤ ℚ P Q ℤ ℚ (3 : ℚ) (2 : ℤ) (Polynomial.X : P)
  calc
    _ = readQ (((3 : ℚ) * algebraMap ℤ ℚ (2 : ℤ)) ⊗ₜ[Q]
        KaehlerDifferential.D ℚ Q (algebraMap P Q (Polynomial.X : P))) :=
      congrArg readQ hmap
    _ = 6 := by
      change readQ ((3 * (2 : ℚ)) ⊗ₜ[Q] KaehlerDifferential.D ℚ Q
        (algebraMap P Q (Polynomial.X : P))) = 6
      rw [algebraMap_X, readQ_tmul_D]
      simp only [Polynomial.coeff_X_one, mul_one]
      norm_num

example : Algebra.IsPushout ℤ ℚ P Q := inferInstance

example : coefficientDerivativeQ (Polynomial.X : Q) = (1 : ℚ) :=
  Polynomial.mkDerivation_X _ _

example : readQ expectedTarget = 6 := independent_target_value

example : readZ sourcePoint = (2 : ℤ) := by
  change coefficientDerivativeZ.liftKaehlerDifferential.liftBaseChange ℤ
    ((2 : ℤ) ⊗ₜ[P] KaehlerDifferential.D ℤ P (Polynomial.X : P)) = (2 : ℤ)
  rw [LinearMap.liftBaseChange_tmul, Derivation.liftKaehlerDifferential_comp_D]
  have hX : coefficientDerivativeZ (Polynomial.X : P) = (1 : ℤ) :=
    Polynomial.mkDerivation_X ℤ (1 : ℤ)
  rw [hX]
  rfl

example : readQ (KaehlerDifferential.coefficientMapOfRingSquare square sourcePoint) = 2 :=
  square_map_value

example :
    readQ (KaehlerDifferential.coefficientBaseChangeMapOfRingSquareOfAlgebra
      ℤ ℚ P Q ℤ ℚ square rfl inputPoint) = 6 := scalar_square_value

example :
    letI : Algebra ℤ ℚ := square.coefficient.toAlgebra
    readQ (KaehlerDifferential.coefficientBaseChangeMapOfRingSquare square
      ((3 : ℚ) ⊗ₜ[ℤ] sourcePoint)) = 6 := raw_scalar_square_value

example :
    readQ (KaehlerDifferential.coefficientPushoutEquiv ℤ ℚ P Q ℤ ℚ inputPoint) = 6 :=
  pushout_value

example : KaehlerDifferential.coefficientPushoutEquiv ℤ ℚ P Q ℤ ℚ inputPoint ≠ 0 := by
  intro h
  have hz := congrArg readQ h
  rw [pushout_value, map_zero] at hz
  norm_num at hz

end CoefficientValue

end MathlibExtTest.ScalarExtensionKaehlerTransport
