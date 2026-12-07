/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrumLocalization
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Localization.Away.Basic

/-!
On the localization at the polynomial variable, a two-point family can send the variable to
`2` and `3` in `ZMod 5`. The inverse has values `3` and `2`. A point sending the variable to
zero cannot extend.
-/

noncomputable section

open CategoryTheory MonoidalCategory Opposite WeilSpectrum
open scoped CommRingObj RingObj

namespace WeilSpectrumLocalizationTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev P := Polynomial ℤ
private abbrev R := ZMod 5
private abbrev M := Submonoid.powers (Polynomial.X : P)
private abbrev L := Localization.Away (Polynomial.X : P)

private def scalars : ℤ →+* (𝟙_ (Type 0) ⟶ R) := Int.castRingHom _

private def coordinate : Bool ⟶ R := ↾fun b ↦ if b then 3 else 2
private def reciprocal : Bool ⟶ R := ↾fun b ↦ if b then 2 else 3
private def flip : Bool ⟶ Bool := ↾Bool.not

private def point (x : Bool ⟶ R) : PointHom scalars P Bool :=
  letI := PolynomialLocus.scalarAlgebra R scalars Bool
  Polynomial.aeval x

private theorem point_X (x : Bool ⟶ R) : point x Polynomial.X = x := by
  let := PolynomialLocus.scalarAlgebra R scalars Bool
  exact Polynomial.aeval_X x

private theorem coordinate_unit : IsUnit coordinate := by
  refine ⟨⟨coordinate, reciprocal, ?_, ?_⟩, rfl⟩ <;>
    apply ConcreteCategory.hom_ext <;> intro b <;> cases b <;> decide

private theorem inverts (m : M) : IsUnit (point coordinate m) := by
  let := PolynomialLocus.scalarAlgebra R scalars Bool
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp m.property
  rw [← hn, map_pow, point_X]
  exact coordinate_unit.pow n

private def nativePoint : PointHom scalars L Bool :=
  letI := PolynomialLocus.scalarAlgebra R scalars Bool
  IsLocalization.liftAlgHom (f := point coordinate) inverts

private def xDenom : M := ⟨Polynomial.X, ⟨1, pow_one _⟩⟩
private def xInv : L := IsLocalization.mk' L 1 xDenom

private theorem native_X : nativePoint (algebraMap P L Polynomial.X) = coordinate := by
  let := PolynomialLocus.scalarAlgebra R scalars Bool
  exact (IsLocalization.lift_eq inverts Polynomial.X).trans (point_X coordinate)

private theorem native_inv : nativePoint xInv = reciprocal := by
  let := PolynomialLocus.scalarAlgebra R scalars Bool
  apply (IsLocalization.lift_mk'_spec inverts 1 reciprocal xDenom).2
  change point coordinate 1 = point coordinate Polynomial.X * reciprocal
  rw [map_one, point_X]
  apply ConcreteCategory.hom_ext
  intro b
  cases b <;> decide

example : nativePoint (algebraMap P L Polynomial.X) false = 2 ∧ nativePoint xInv false = 3 := by
  rw [native_X, native_inv]
  exact ⟨rfl, rfl⟩

private def restricted : PointHom scalars L Bool := (presheaf scalars L).map flip.op nativePoint

example : restricted (algebraMap P L Polynomial.X) false = 3 ∧ restricted xInv false = 2 := by
  change (flip ≫ nativePoint (algebraMap P L Polynomial.X)) false = 3 ∧
    (flip ≫ nativePoint xInv) false = 2
  rw [native_X, native_inv]
  exact ⟨rfl, rfl⟩

private def inverted : (invertingSubfunctor scalars M).toFunctor.obj (op Bool) :=
  ⟨point coordinate, inverts⟩

example : (localizationPointEquiv scalars M L Bool).symm inverted = nativePoint := rfl

example :
    let point : (invertingSubfunctor scalars M).toFunctor.obj (op Bool) :=
      (invertingSubfunctor scalars M).toFunctor.map flip.op inverted
    point.val Polynomial.X false = 3 := by
  change (flip ≫ WeilSpectrumLocalizationTest.point coordinate Polynomial.X) false = 3
  rw [point_X]
  rfl

example :
    let i := CommAlgCat.ofHom (IsScalarTower.toAlgHom ℤ P L)
    let descended : PointHom scalars P Bool :=
      ((presheafFunctor scalars).map i.op).app (op Bool) nativePoint
    descended Polynomial.X false = 2 := by
  change nativePoint (algebraMap P L Polynomial.X) false = 2
  rw [native_X]
  rfl

example : (localizationPointEquiv scalars M L Bool) restricted =
    (invertingSubfunctor scalars M).toFunctor.map flip.op
      ((localizationPointEquiv scalars M L Bool) nativePoint) := by
  have h := (localizationPresheafIso scalars M L).hom.naturality flip.op
  exact congrArg (fun f ↦ f nativePoint) h

example : (localizationPointEquiv scalars M L Bool).symm
    ((invertingSubfunctor scalars M).toFunctor.map flip.op inverted) = restricted := by
  have h := (localizationPresheafIso scalars M L).inv.naturality flip.op
  exact congrArg (fun f ↦ f inverted) h

private theorem zero_not_inverting : ¬ ∀ m : M, IsUnit (point (0 : Bool ⟶ R) m) := by
  intro h
  have hx : IsUnit (point (0 : Bool ⟶ R) Polynomial.X) := h xDenom
  rw [point_X] at hx
  obtain ⟨unit, hunit⟩ := hx
  have hmul := unit.val_inv
  rw [hunit, zero_mul] at hmul
  exact (by decide : (0 : R) ≠ 1) (congrArg (fun arrow : Bool ⟶ R ↦ arrow false) hmul)

example :
    letI := PolynomialLocus.scalarAlgebra R scalars Bool
    ¬ ∃ q : PointHom scalars L Bool,
      q.comp (IsScalarTower.toAlgHom ℤ P L) = point (0 : Bool ⟶ R) := by
  let := PolynomialLocus.scalarAlgebra R scalars Bool
  rintro ⟨q, hq⟩
  apply zero_not_inverting
  intro m
  rw [← hq]
  exact (IsLocalization.map_units L m).map q

-- Read restriction directly through the forward function of the localization equivalence.
example :
    ((localizationPointEquiv scalars M L Bool).toFun nativePoint).val Polynomial.X false = 2 := by
  change nativePoint (algebraMap P L Polynomial.X) false = 2
  let := PolynomialLocus.scalarAlgebra R scalars Bool
  have h : nativePoint (algebraMap P L Polynomial.X) = coordinate :=
    (IsLocalization.lift_eq inverts Polynomial.X).trans (point_X coordinate)
  exact (congrArg (fun f : Bool ⟶ R ↦ f false) h).trans rfl

private def flippedInverted : (invertingSubfunctor scalars M).toFunctor.obj (op Bool) :=
  (invertingSubfunctor scalars M).toFunctor.map flip.op inverted

-- Extend the flipped point itself and compute on the variable and the fraction `1/X`.
example :
    ((localizationPointEquiv scalars M L Bool).symm flippedInverted)
        (algebraMap P L Polynomial.X) false = 3 ∧
      ((localizationPointEquiv scalars M L Bool).symm flippedInverted) xInv false = 2 := by
  let := PolynomialLocus.scalarAlgebra R scalars Bool
  have hX : flippedInverted.val Polynomial.X = flip ≫ coordinate := by
    change flip ≫ point coordinate Polynomial.X = flip ≫ coordinate
    rw [point_X]
  let extension : PointHom scalars L Bool :=
    IsLocalization.liftAlgHom (f := flippedInverted.val) flippedInverted.property
  change extension (algebraMap P L Polynomial.X) false = 3 ∧ extension xInv false = 2
  have hExtensionX : extension (algebraMap P L Polynomial.X) = flip ≫ coordinate :=
    (IsLocalization.lift_eq flippedInverted.property Polynomial.X).trans hX
  have hExtensionInv : extension xInv = coordinate := by
    apply (IsLocalization.lift_mk'_spec flippedInverted.property 1 coordinate xDenom).2
    change flippedInverted.val 1 = flippedInverted.val Polynomial.X * coordinate
    rw [map_one, hX]
    apply ConcreteCategory.hom_ext
    intro b
    cases b <;> decide
  rw [hExtensionX, hExtensionInv]
  exact ⟨rfl, rfl⟩

end WeilSpectrumLocalizationTest
