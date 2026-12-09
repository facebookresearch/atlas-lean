/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrumLocalization
import all MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrumLocalization
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.CategoryTheory.Subfunctor.Image
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Localization.Away.Basic

/-!
A polynomial point taking the variable to `3` and `2` in `ZMod 4` does not
extend across the localization. After restricting to the first Boolean value,
the same point does extend, since `3` is a unit.
-/

noncomputable section

open CategoryTheory MonoidalCategory Opposite WeilSpectrum
open scoped CommRingObj RingObj

namespace WeilSpectrumLocalizationTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev Four := ZMod 4
private abbrev Stage := 𝟙_ (Type 0)
private abbrev scalarsFour : ℤ →+* (Stage ⟶ Four) := Int.castRingHom _

private def fullValue : Bool ⟶ Four := ↾fun b ↦ if b then 2 else 3

private def fullPoint : PointHom scalarsFour P Bool :=
  letI := PolynomialLocus.scalarAlgebra Four scalarsFour Bool
  Polynomial.aeval fullValue

private theorem full_X : fullPoint Polynomial.X = fullValue := by
  let := PolynomialLocus.scalarAlgebra Four scalarsFour Bool
  exact Polynomial.aeval_X fullValue

private def keepFalse : Stage ⟶ Bool := ↾fun _ ↦ false

example : ¬Function.Surjective (fun b : Stage ↦ keepFalse b) := by
  intro h
  obtain ⟨b, hb⟩ := h true
  exact (by decide : false ≠ true) hb

private def downToTwo : Four →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)

private theorem two_nonunit : ¬IsUnit (2 : Four) := by
  intro h
  have hz : downToTwo (2 : Four) = 0 := (map_ofNat downToTwo 2).trans rfl
  exact not_isUnit_zero (hz ▸ h.map downToTwo)

private def scalarUnit : Fourˣ := ⟨3, 3, by decide, by decide⟩

example : IsUnit (fullPoint Polynomial.X false) ∧ fullPoint Polynomial.X true ≠ 0 ∧
    ¬IsUnit (fullPoint Polynomial.X true) := by
  rw [full_X]
  exact ⟨⟨scalarUnit, rfl⟩, by decide, two_nonunit⟩

private def atTrue : (Bool ⟶ Four) →+* Four where
  toFun z := z true
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private theorem full_not_inverting :
    fullPoint ∉ (invertingSubfunctor scalarsFour M).obj (op Bool) := by
  intro h
  have hx : IsUnit (fullPoint Polynomial.X) := h xDenom
  have hbad : IsUnit (fullPoint Polynomial.X true) := hx.map atTrue
  rw [full_X] at hbad
  exact two_nonunit hbad

private abbrev localizationMap : presheaf scalarsFour L ⟶ presheaf scalarsFour P :=
  (presheafFunctor scalarsFour).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom ℤ P L)).op

example : fullPoint ∉ (Subfunctor.range localizationMap).obj (op Bool) := by
  let := PolynomialLocus.scalarAlgebra Four scalarsFour Bool
  rintro ⟨q, hq⟩
  apply full_not_inverting
  intro m
  change localizationMap.app (op Bool) q = fullPoint at hq
  rw [← hq]
  change IsUnit (q (algebraMap P L (m : P)))
  exact (IsLocalization.map_units L m).map q

private def restrictedPoint : PointHom scalarsFour P Stage :=
  (presheaf scalarsFour P).map keepFalse.op fullPoint

private def retainedValue : Stage ⟶ Four := ↾fun _ ↦ 3

private theorem restricted_X : restrictedPoint Polynomial.X = retainedValue :=
  (presheaf_map_apply scalarsFour keepFalse fullPoint Polynomial.X).trans
    (congrArg (fun f : Bool ⟶ Four ↦ keepFalse ≫ f) full_X)

private def retainedUnit : (Stage ⟶ Four)ˣ where
  val := retainedValue
  inv := retainedValue
  val_inv := ConcreteCategory.hom_ext _ _ fun _ ↦ (by decide : (3 : Four) * 3 = 1)
  inv_val := ConcreteCategory.hom_ext _ _ fun _ ↦ (by decide : (3 : Four) * 3 = 1)

private theorem restricted_inverts (m : M) : IsUnit (restrictedPoint m) := by
  let := PolynomialLocus.scalarAlgebra Four scalarsFour Stage
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp m.property
  rw [← hn, map_pow, restricted_X]
  exact (show IsUnit retainedValue from ⟨retainedUnit, rfl⟩).pow n

private def restrictedInverting : (invertingSubfunctor scalarsFour M).toFunctor.obj (op Stage) :=
  ⟨restrictedPoint, restricted_inverts⟩

private abbrev extendedRestriction : PointHom scalarsFour L Stage :=
  (localizationPointEquiv scalarsFour M L Stage).symm restrictedInverting

/-- The actual localization map recovers the entire restricted point. -/
example : restrictedPoint ∈ (Subfunctor.range localizationMap).obj (op Stage) := by
  refine ⟨extendedRestriction, ?_⟩
  let := PolynomialLocus.scalarAlgebra Four scalarsFour Stage
  apply AlgHom.ext
  intro a
  change (IsLocalization.liftAlgHom (f := restrictedPoint) restricted_inverts)
    (algebraMap P L a) = restrictedPoint a
  exact IsLocalization.lift_eq restricted_inverts a

end WeilSpectrumLocalizationTest
