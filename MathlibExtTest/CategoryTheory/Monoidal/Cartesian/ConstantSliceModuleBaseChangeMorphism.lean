/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.ConstantSliceModuleBaseChange
import MathlibExt.CategoryTheory.Comma.Over.OverPostFiniteProducts
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Limits.Types.Limits

/-! A signed linear map into a distinct module carrier is evaluated on both sides of base change. -/

noncomputable section

open CategoryTheory Limits
open scoped CategoryTheory.Obj MonObj AddMonObj RingObj ModuleObj

namespace ConstantSliceModuleMorphismTest

attribute [local instance] Over.cartesianMonoidalCategory Over.braidedCategory

local instance (X : Type) : (Over.star X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _

local instance : CommRingObj (C := Type) ℤ where
  zero := ↾fun _ ↦ 0
  add := ↾fun p ↦ p.1 + p.2
  neg := ↾fun x ↦ -x
  one := ↾fun _ ↦ 1
  mul := ↾fun p ↦ p.1 * p.2
  zero_add := by ext p; exact _root_.zero_add p.2
  add_zero := by ext p; exact _root_.add_zero p.1
  add_assoc := by ext p; exact _root_.add_assoc p.1.1 p.1.2 p.2
  left_neg := by ext x; exact neg_add_cancel x
  right_neg := by ext x; exact add_neg_cancel x
  add_comm := by ext p; exact _root_.add_comm p.2 p.1
  one_mul := by ext p; exact _root_.one_mul p.2
  mul_one := by ext p; exact _root_.mul_one p.1
  mul_assoc := by ext p; exact _root_.mul_assoc p.1.1 p.1.2 p.2
  mul_add := by ext p; exact _root_.mul_add p.1 p.2.1 p.2.2
  add_mul := by ext p; exact _root_.add_mul p.1.1 p.1.2 p.2
  mul_comm := by ext p; exact _root_.mul_comm p.2 p.1

private abbrev R : CommRingObjCat Type := ⟨ℤ⟩
private abbrev r := (CommRingObjCat.forget₂RingObjCat Type).obj R
private abbrev M := ModuleObjCat.regular r.X

private def carrier : ULift.{0} ℤ ≅ ℤ where
  hom := ↾ULift.down
  inv := ↾ULift.up
  hom_inv_id := ConcreteCategory.hom_ext _ _ (fun _ ↦ rfl)
  inv_hom_id := ConcreteCategory.hom_ext _ _ (fun _ ↦ rfl)

private abbrev N := ModuleObjCat.ofCarrierIso M carrier

private def signed : M ⟶ M := ModuleObjCat.Hom.ofPointLaws (↾fun z : ℤ ↦ z * (-3))
  (fun x y ↦ ConcreteCategory.hom_ext _ _ fun b ↦ Int.add_mul (x b) (y b) (-3))
  (fun a x ↦ ConcreteCategory.hom_ext _ _ fun b ↦ Int.mul_assoc (a b) (x b) (-3))

private def linear : M ⟶ N := signed ≫ (ModuleObjCat.ofCarrierIsoIso M carrier).inv

private def f : Fin 3 ⟶ Bool := ↾fun i ↦ i == 1
private abbrev S := Over.star Bool
private abbrev T := Over.star (Fin 3)
private abbrev P := Over.pullback f
private abbrev rY := (CommRingObjCat.forget₂RingObjCat (Over Bool)).obj (S.mapCommRingObj.obj R)
private abbrev source := P.obj (S.obj M.X)
private abbrev target := T.obj N.X

private def oldMap : S.obj M.X ⟶ S.obj N.X := ((S.mapModuleObj r).map linear).hom
private def pulledMap : source ⟶ P.obj (S.obj N.X) :=
  ((P.mapModuleObj rY).map ((S.mapModuleObj r).map linear)).hom
private def newMap : T.obj M.X ⟶ target := ((T.mapModuleObj r).map linear).hom

private def compareM : source ⟶ T.obj M.X := (Over.constantModulePullbackIso f R M).2.hom.hom
private def compareN : P.obj (S.obj N.X) ⟶ target :=
  (Over.constantModulePullbackIso f R N).2.hom.hom

private def pullThenCompare : source ⟶ target := pulledMap ≫ compareN
private def compareThenMap : source ⟶ target := compareM ≫ newMap

private abbrev inputFiber : (S.obj M.X).left ⟶ M.X := Limits.prod.snd
private abbrev midFiber : (T.obj M.X).left ⟶ M.X := Limits.prod.snd
private abbrev oldOutputFiber : (S.obj N.X).left ⟶ N.X := Limits.prod.snd
private abbrev outputFiber : target.left ⟶ N.X := Limits.prod.snd

private theorem pull_then_compare_fiber : pullThenCompare.left ≫ outputFiber =
    pullback.fst (S.obj M.X).hom f ≫ inputFiber ≫ linear.hom := by
  have cn : compareN.left ≫ outputFiber = pullback.fst (S.obj N.X).hom f ≫ oldOutputFiber :=
    starPullbackIsoStar_hom_app_left_snd f N.X
  have pp : pulledMap.left ≫ pullback.fst (S.obj N.X).hom f =
      pullback.fst (S.obj M.X).hom f ≫ oldMap.left :=
    pullback.lift_fst _ _ _
  have op : oldMap.left ≫ oldOutputFiber = inputFiber ≫ linear.hom :=
    Limits.prod.map_snd (𝟙 Bool) linear.hom
  change (pulledMap.left ≫ compareN.left) ≫ outputFiber = _
  rw [Category.assoc, cn, reassoc_of% pp, op]

private theorem compare_then_map_fiber : compareThenMap.left ≫ outputFiber =
    pullback.fst (S.obj M.X).hom f ≫ inputFiber ≫ linear.hom := by
  have cm : compareM.left ≫ midFiber = pullback.fst (S.obj M.X).hom f ≫ inputFiber :=
    starPullbackIsoStar_hom_app_left_snd f M.X
  have np : newMap.left ≫ outputFiber = midFiber ≫ linear.hom :=
    Limits.prod.map_snd (𝟙 (Fin 3)) linear.hom
  change (compareM.left ≫ newMap.left) ≫ outputFiber = _
  rw [Category.assoc, np, reassoc_of% cm]

private def point (label : Fin 3) (z : ℤ) : PUnit ⟶ source.left :=
  let x : PUnit ⟶ Fin 3 := ↾fun _ ↦ label
  let value : PUnit ⟶ ℤ := ↾fun _ ↦ z
  pullback.lift (Limits.prod.lift (x ≫ f) value) x (by
    exact (congrArg (fun p : (S.obj M.X).left ⟶ Bool ↦ Limits.prod.lift (x ≫ f) value ≫ p)
      (Over.star_obj_hom Bool M.X)).trans (Limits.prod.lift_fst (x ≫ f) value))

private def readAt (path : source ⟶ target) (label : Fin 3) (z : ℤ) : ULift.{0} ℤ × Fin 3 :=
  ((point label z ≫ path.left ≫ outputFiber) PUnit.unit,
    (point label z ≫ path.left ≫ target.hom) PUnit.unit)

private theorem read_route (path : source ⟶ target)
    (hp : path.left ≫ outputFiber = pullback.fst (S.obj M.X).hom f ≫ inputFiber ≫ linear.hom)
    (label : Fin 3) (z : ℤ) : readAt path label z = (linear.hom z, label) := by
  let x : PUnit ⟶ Fin 3 := ↾fun _ ↦ label
  let value : PUnit ⟶ ℤ := ↾fun _ ↦ z
  have first : point label z ≫ pullback.fst (S.obj M.X).hom f =
      Limits.prod.lift (x ≫ f) value := pullback.lift_fst _ _ _
  have second : point label z ≫ source.hom = x := pullback.lift_snd _ _ _
  apply Prod.ext
  · change (point label z ≫ path.left ≫ outputFiber) PUnit.unit = _
    rw [hp, reassoc_of% first]
    exact congrArg (fun q : PUnit ⟶ N.X ↦ q PUnit.unit)
      (Limits.prod.lift_snd_assoc (x ≫ f) value linear.hom)
  · change (point label z ≫ path.left ≫ target.hom) PUnit.unit = _
    rw [Over.w, second]
    rfl

example : readAt pullThenCompare 1 4 = (ULift.up (-12), 1) ∧
    readAt pullThenCompare 2 (-7) = (ULift.up 21, 2) :=
  ⟨(read_route _ pull_then_compare_fiber 1 4).trans rfl,
    (read_route _ pull_then_compare_fiber 2 (-7)).trans rfl⟩

example : readAt compareThenMap 1 4 = (ULift.up (-12), 1) ∧
    readAt compareThenMap 2 (-7) = (ULift.up 21, 2) :=
  ⟨(read_route _ compare_then_map_fiber 1 4).trans rfl,
    (read_route _ compare_then_map_fiber 2 (-7)).trans rfl⟩

end ConstantSliceModuleMorphismTest
