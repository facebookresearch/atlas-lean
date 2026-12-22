/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.FixedCoefficientRings
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Coefficients fixed by forgetting a second coordinate

On pairs of types, first projection has the right adjoint that appends a singleton.
A coefficient `ZMod 4` in the first coordinate survives both comparisons. A second
coordinate `ZMod 2` instead of the singleton is not fixed by the original unit.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace FixedCoefficientRingsTest

private abbrev C := Type × Type

private def terminalCone : LimitCone (Functor.empty C) :=
  ⟨asEmptyCone ((PUnit, PUnit) : C),
    IsTerminal.ofUniqueHom (fun _ ↦ Prod.mkHom (↾fun _ ↦ PUnit.unit) (↾fun _ ↦ PUnit.unit))
      (fun _ _ ↦ CategoryTheory.Prod.hom_ext
        (ConcreteCategory.ext_apply fun _ ↦ Subsingleton.elim _ _)
        (ConcreteCategory.ext_apply fun _ ↦ Subsingleton.elim _ _))⟩

private def binaryCone (X Y : C) : LimitCone (pair X Y) := by
  let p : (X.1 × Y.1, X.2 × Y.2) ⟶ X := Prod.mkHom (↾Prod.fst) (↾Prod.fst)
  let q : (X.1 × Y.1, X.2 × Y.2) ⟶ Y := Prod.mkHom (↾Prod.snd) (↾Prod.snd)
  refine ⟨BinaryFan.mk p q, BinaryFan.IsLimit.mk _
    (fun f g ↦ Prod.mkHom (↾fun x ↦ (f.1 x, g.1 x)) (↾fun x ↦ (f.2 x, g.2 x))) ?_ ?_ ?_⟩
  · intros; rfl
  · intros; rfl
  · intro W f g h hp hq
    rw [BinaryFan.mk_fst] at hp
    rw [BinaryFan.mk_snd] at hq
    have hp₁ : h.1 ≫ (↾Prod.fst) = f.1 := congrArg Prod.fst hp
    have hq₁ : h.1 ≫ (↾Prod.snd) = g.1 := congrArg Prod.fst hq
    have hp₂ : h.2 ≫ (↾Prod.fst) = f.2 := congrArg Prod.snd hp
    have hq₂ : h.2 ≫ (↾Prod.snd) = g.2 := congrArg Prod.snd hq
    apply CategoryTheory.Prod.hom_ext
    · apply ConcreteCategory.ext_apply
      intro x
      have hleft := ConcreteCategory.congr_hom hp₁ x
      have hright := ConcreteCategory.congr_hom hq₁ x
      change (h.1 x).1 = f.1 x at hleft
      change (h.1 x).2 = g.1 x at hright
      exact Prod.ext hleft hright
    · apply ConcreteCategory.ext_apply
      intro x
      have hleft := ConcreteCategory.congr_hom hp₂ x
      have hright := ConcreteCategory.congr_hom hq₂ x
      change (h.2 x).1 = f.2 x at hleft
      change (h.2 x).2 = g.2 x at hright
      exact Prod.ext hleft hright

local instance : CartesianMonoidalCategory C := .ofChosenFiniteProducts terminalCone binaryCone
attribute [local instance] BraidedCategory.ofCartesianMonoidalCategory

private abbrev F : C ⥤ Type := CategoryTheory.Prod.fst Type Type
private abbrev G : Type ⥤ C := CategoryTheory.Prod.sectL Type (D := Type) PUnit
private def forgetSecond : F ⊣ G where
  unit :=
    { app X := Prod.mkHom (𝟙 X.1) (↾fun _ ↦ PUnit.unit)
      naturality X Y f := by
        apply CategoryTheory.Prod.hom_ext
        · change f.1 ≫ 𝟙 Y.1 = 𝟙 X.1 ≫ f.1
          simp
        · apply ConcreteCategory.ext_apply
          intro x
          rfl }
  counit := { app X := 𝟙 X }
  left_triangle_components X := by
    change (𝟙 X.1) ≫ 𝟙 X.1 = 𝟙 X.1
    simp
  right_triangle_components X := by
    apply CategoryTheory.Prod.hom_ext
    · change 𝟙 X ≫ 𝟙 X = 𝟙 X
      simp
    · apply ConcreteCategory.ext_apply
      intro x
      cases x
      rfl

private abbrev P := forgetSecond.toMonad.fixedPointProperty

private theorem fixed_iff (X : C) : P X ↔ Nonempty (Unique X.2) := by
  obtain ⟨X, Y⟩ := X
  change IsIso (Prod.mkHom (𝟙 X) (↾fun _ : Y ↦ PUnit.unit)) ↔ Nonempty (Unique Y)
  rw [isIso_prod_iff]
  constructor
  · rintro ⟨_, h⟩
    let _ := h
    exact ⟨(asIso (↾fun _ : Y ↦ PUnit.unit)).toEquiv.unique⟩
  · rintro ⟨h⟩
    let _ := h
    exact ⟨inferInstance, (CategoryTheory.isIso_iff_bijective _).mpr
      (Equiv.ofUnique Y PUnit).bijective⟩

local instance fixedMonoidal : P.IsMonoidal where
  prop_unit := (fixed_iff _).mpr ⟨inferInstanceAs (Unique PUnit)⟩
  prop_tensor X Y hx hy := by
    let x := ((fixed_iff X).mp hx).some
    let y := ((fixed_iff Y).mp hy).some
    apply (fixed_iff _).mpr
    change Nonempty (Unique (X.2 × Y.2))
    exact ⟨{ default := (x.default, y.default), uniq := fun p ↦ Prod.ext (x.uniq _) (y.uniq _) }⟩

local instance : G.IsRightAdjoint := forgetSecond.isRightAdjoint
local instance rightMonoidal : G.Monoidal := Functor.Monoidal.ofChosenFiniteProducts G

private abbrev firstRing : CommRingObjCat Type :=
  { X := ZMod 4, commRingObj := PointwiseRingTest.typeCommRingObj (ZMod 4) }

private abbrev R : CommRingObjCat C :=
  (@Functor.mapCommRingObj Type _ _ _ C _ _ _ G rightMonoidal).obj firstRing

private def fixedRing : ObjectProperty.FullSubcategory (fun R : CommRingObjCat C ↦ P R.X) := by
  refine ⟨R, ?_⟩
  change P ((ZMod 4, PUnit) : C)
  exact (fixed_iff _).mpr ⟨inferInstanceAs (Unique PUnit)⟩

local instance : CartesianMonoidalCategory P.FullSubcategory :=
  @ObjectProperty.subcategoryCartesian C _ _ P fixedMonoidal
local instance : BraidedCategory P.FullSubcategory :=
  @ObjectProperty.subcategoryBraided C _ _ _ P fixedMonoidal
private abbrev comparison :=
  @CategoryTheory.Adjunction.fixedCoefficientRingEquivalence C _ _ _ Type _ F G
    forgetSecond fixedMonoidal

example : ¬ P ((ZMod 4, ZMod 2) : C) := by
  intro h
  obtain ⟨u⟩ := (fixed_iff _).mp h
  exact (by decide : (0 : ZMod 2) ≠ 1) ((u.uniq 0).trans (u.uniq 1).symm)

example : ((comparison.counitIso.hom.app fixedRing).hom.hom).1 (2 : ZMod 4) = (2 : ZMod 4) := rfl
example : ((comparison.counitIso.inv.app fixedRing).hom.hom).1 (3 : ZMod 4) = (3 : ZMod 4) := rfl

example : ((comparison.unitIso.hom.app (comparison.inverse.obj fixedRing)).hom.hom).1
    (3 : ZMod 4) = (3 : ZMod 4) := rfl
example : ((comparison.unitIso.inv.app (comparison.inverse.obj fixedRing)).hom.hom).1
    (2 : ZMod 4) = (2 : ZMod 4) := rfl

end FixedCoefficientRingsTest
