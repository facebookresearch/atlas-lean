/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import
  MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusSingleUnitAdditiveNaturality
public import
  MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusSingleUnitNormalization
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Data.ZMod.Basic

/-!
# A degree-one singleton unit with a nonidentity coefficient map

The coefficient object is the integer module `ZMod 4`. Its class is formed
by the actual singleton unit for the identity functor before applying the
normalized reader. The coefficient transformation is `id + id`. Its first
image reads as `2`, and its second image is zero because `2 * 2 = 0` in
`ZMod 4`.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.RightDerivedPlusSingletonZModFour

abbrev C := ModuleCat.{0} ℤ
abbrev F : C ⥤ C := 𝟭 C
abbrev X : C := ModuleCat.of ℤ (ZMod 4)

/-- The actual additive coefficient transformation, defined before its derived map. -/
def coefficient : F ⟶ F := 𝟙 F + 𝟙 F

theorem coefficient_apply (x : X) : coefficient.app X x = x + x := rfl

variable [HasDerivedCategory.{1} C]

abbrev singleValue : C :=
  (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor C 1).obj
    ((DerivedCategory.Plus.singleFunctor C 1).obj X)

def unit : X ⟶ singleValue := (F.rightDerivedFunctorPlusSingleUnit 1).app X

def derivedCoefficient : singleValue ⟶ singleValue :=
  (DerivedCategory.Plus.homologyFunctor C 1).map
    (coefficient.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C 1).obj X))

def rawClass : singleValue := unit (1 : ZMod 4)
def doubledClass : singleValue := derivedCoefficient rawClass
def twiceDoubledClass : singleValue := derivedCoefficient doubledClass

def reader : singleValue ⟶ X :=
  (F.rightDerivedFunctorPlusSingleHomologyIsoSelf 1).hom.app X

/-- This equation is the proved original unit normalization, not an input. -/
theorem unit_reader : unit ≫ reader = 𝟙 X := by
  simpa only [unit, reader, NatTrans.comp_app, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id] using
    NatTrans.congr_app (F.rightDerivedFunctorPlusSingleUnit_normalized 1) X

theorem reader_unit (x : X) : reader (unit x) = x := by
  simpa only [ModuleCat.comp_apply, ModuleCat.id_apply] using
    congrArg (fun f : X ⟶ X => f x) unit_reader

/-- The actual derived coefficient map carries the unit class of x to that of 2x. -/
theorem derivedCoefficient_unit (x : X) : derivedCoefficient (unit x) = unit (x + x) := by
  have h : unit ≫ derivedCoefficient = coefficient.app X ≫ unit := by
    simpa only [unit, derivedCoefficient, NatTrans.comp_app, whiskerLeft_app,
      whiskerRight_app] using
      NatTrans.congr_app (coefficient.rightDerivedFunctorPlusSingleUnit_naturality_all_degrees 1) X
  simpa only [ModuleCat.comp_apply, coefficient_apply] using
    congrArg (fun f : X ⟶ singleValue => f x) h

theorem reader_rawClass : reader rawClass = (1 : ZMod 4) := reader_unit 1

theorem reader_doubledClass : reader doubledClass = (2 : ZMod 4) := by
  change reader (derivedCoefficient (unit 1)) = _
  rw [derivedCoefficient_unit, reader_unit]
  decide

theorem rawClass_ne_zero : rawClass ≠ 0 := by
  intro h
  have hz : reader rawClass = 0 := by rw [h]; exact reader.hom.map_zero
  rw [reader_rawClass] at hz
  exact (by decide : (1 : ZMod 4) ≠ 0) hz

theorem doubledClass_ne_zero : doubledClass ≠ 0 := by
  intro h
  have hz : reader doubledClass = 0 := by rw [h]; exact reader.hom.map_zero
  rw [reader_doubledClass] at hz
  exact (by decide : (2 : ZMod 4) ≠ 0) hz

theorem doubledClass_ne_rawClass : doubledClass ≠ rawClass := by
  intro h
  have hz : (2 : ZMod 4) = 1 := by rw [← reader_doubledClass, h, reader_rawClass]
  exact (by decide : (2 : ZMod 4) ≠ 1) hz

theorem twiceDoubledClass_eq_zero : twiceDoubledClass = 0 := by
  change derivedCoefficient (derivedCoefficient (unit 1)) = 0
  rw [derivedCoefficient_unit, derivedCoefficient_unit]
  have h : ((1 : ZMod 4) + 1) + (1 + 1) = 0 := by decide
  rw [h]
  exact unit.hom.map_zero

example : letI := HasDerivedCategory.standard C
    rawClass ≠ 0 ∧ doubledClass ≠ 0 ∧ doubledClass ≠ rawClass ∧ twiceDoubledClass = 0 := by
  letI := HasDerivedCategory.standard C
  exact ⟨rawClass_ne_zero, doubledClass_ne_zero, doubledClass_ne_rawClass,
    twiceDoubledClass_eq_zero⟩

end MathlibExtTest.RightDerivedPlusSingletonZModFour
