/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.ConstantSliceModuleBaseChange
import MathlibExt.CategoryTheory.Comma.Over.OverPostFiniteProducts
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
The inverse constant-module comparisons retain the signed fiber and recover the old base
labels of independently supplied points. The intermediate label is visible in the iterated
pullback, and the two base maps do not commute.
-/

noncomputable section

open CategoryTheory Limits
open scoped CommRingObj RingObj

namespace ConstantSliceModuleTwoBaseInverseTests

attribute [local instance] Over.cartesianMonoidalCategory Over.braidedCategory
attribute [local instance] PointwiseRingTest.typeCommRingObj

local instance (X : Type) : (Over.star X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _

private abbrev Label := Fin 3
private def f : (Label : Type) ⟶ Label := ↾(Equiv.swap 0 1 : Equiv.Perm Label)
private def g : (Label : Type) ⟶ Label := ↾(Equiv.swap 1 2 : Equiv.Perm Label)
private abbrev B := (Over.star (Label : Type)).obj ℤ
private abbrev R : CommRingObjCat Type := ⟨ℤ⟩
private abbrev M := ModuleObjCat.regular R.X
private abbrev fiber : B.left ⟶ ℤ := Limits.prod.snd
private abbrev P := Over.pullback f
private abbrev Q := Over.pullback g

private abbrev inverse (a : (Label : Type) ⟶ Label) : B ⟶ (Over.pullback a).obj B :=
  (Over.constantModulePullbackIso a R M).2.inv.hom

private def direct : B ⟶ (Over.pullback (f ≫ g)).obj B := inverse (f ≫ g)
private def successive : B ⟶ P.obj (Q.obj B) := inverse f ≫ P.map (inverse g)

private def input (i : Label) (v : ℤ) : (PUnit : Type) ⟶ B.left :=
  Limits.prod.lift (↾fun _ ↦ i) (↾fun _ ↦ v)

private theorem inputBase (i : Label) (v : ℤ) : input i v ≫ B.hom = (↾fun _ ↦ i) := by
  have h : B.hom = (Limits.prod.fst : B.left ⟶ Label) := Over.star_obj_hom Label ℤ
  exact (congrArg (input i v ≫ ·) h).trans (Limits.prod.lift_fst _ _)

private theorem inputFiber (i : Label) (v : ℤ) : input i v ≫ fiber = (↾fun _ ↦ v) :=
  Limits.prod.lift_snd _ _

private theorem invFiber (a : (Label : Type) ⟶ Label) :
    (inverse a).left ≫ pullback.fst B.hom a ≫ fiber = fiber :=
  starPullbackIsoStar_inv_app_left_fst_snd a ℤ

private theorem invNew (a : (Label : Type) ⟶ Label) :
    (inverse a).left ≫ pullback.snd B.hom a = B.hom := Over.w (inverse a)

private theorem invOld (a : (Label : Type) ⟶ Label) :
    (inverse a).left ≫ pullback.fst B.hom a ≫ B.hom = B.hom ≫ a := by
  rw [pullback.condition, ← Category.assoc, invNew]

private theorem stepFst : (P.map (inverse g)).left ≫ pullback.fst (Q.obj B).hom f =
    pullback.fst B.hom f ≫ (inverse g).left := pullback.lift_fst _ _ _

private theorem stepNew : successive.left ≫ pullback.snd (Q.obj B).hom f = B.hom :=
  Over.w successive

private theorem stepMiddle : successive.left ≫ pullback.fst (Q.obj B).hom f ≫
    pullback.snd B.hom g = B.hom ≫ f := by
  simp only [successive, Over.comp_left, Category.assoc, reassoc_of% stepFst, invNew, invOld]

private theorem stepOld : successive.left ≫ pullback.fst (Q.obj B).hom f ≫
    pullback.fst B.hom g ≫ B.hom = B.hom ≫ f ≫ g := by
  rw [pullback.condition, ← reassoc_of% stepMiddle]

private theorem stepFiber : successive.left ≫ pullback.fst (Q.obj B).hom f ≫
    pullback.fst B.hom g ≫ fiber = fiber := by
  simp only [successive, Over.comp_left, Category.assoc, reassoc_of% stepFst, invFiber]

private def readDirect (i : Label) (v : ℤ) : Label × Label × ℤ :=
  ((input i v ≫ direct.left ≫ pullback.snd B.hom (f ≫ g)) PUnit.unit,
    (input i v ≫ direct.left ≫ pullback.fst B.hom (f ≫ g) ≫ B.hom) PUnit.unit,
    (input i v ≫ direct.left ≫ pullback.fst B.hom (f ≫ g) ≫ fiber) PUnit.unit)

private def readSuccessive (i : Label) (v : ℤ) : Label × Label × Label × ℤ :=
  ((input i v ≫ successive.left ≫ pullback.snd (Q.obj B).hom f) PUnit.unit,
    (input i v ≫ successive.left ≫ pullback.fst (Q.obj B).hom f ≫
      pullback.snd B.hom g) PUnit.unit,
    (input i v ≫ successive.left ≫ pullback.fst (Q.obj B).hom f ≫
      pullback.fst B.hom g ≫ B.hom) PUnit.unit,
    (input i v ≫ successive.left ≫ pullback.fst (Q.obj B).hom f ≫
      pullback.fst B.hom g ≫ fiber) PUnit.unit)

example : readDirect 0 (-7) = (0, 2, -7) ∧ readDirect 2 11 = (2, 1, 11) := by
  simp only [readDirect, direct, invNew, invOld, invFiber, inputBase, inputFiber,
    ← Category.assoc (input _ _) B.hom]
  exact ⟨rfl, rfl⟩

example : readSuccessive 0 (-7) = (0, 1, 2, -7) ∧ readSuccessive 2 11 = (2, 2, 1, 11) := by
  simp only [readSuccessive, stepNew, stepMiddle, stepOld, stepFiber, inputBase, inputFiber,
    ← Category.assoc (input _ _) B.hom]
  exact ⟨rfl, rfl⟩

example : (g ≫ f) 0 = (1 : Label) ∧ (g ≫ f) 2 = (0 : Label) := ⟨rfl, rfl⟩

end ConstantSliceModuleTwoBaseInverseTests
