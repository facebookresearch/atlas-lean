/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.ConstantSliceModuleComposition
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Limits.Types.Limits

/-! The scalar and linear-map paths read the same nonzero fibers across two base maps. -/

noncomputable section

open CategoryTheory Limits
open scoped CategoryTheory.Obj MonObj AddMonObj RingObj ModObj ModuleObj

namespace ConstantSliceModuleCompositionTest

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

private def f : Fin 3 ⟶ Bool := ↾fun i ↦ i == 1
private def g : Bool ⟶ Fin 3 := ↾fun b ↦ if b then 1 else 2
private abbrev R : CommRingObjCat Type := ⟨ℤ⟩
private abbrev r := (CommRingObjCat.forget₂RingObjCat Type).obj R
private abbrev M := ModuleObjCat.regular r.X
private abbrev K (X : Type) := ((Over.star X).mapModuleObj r).obj M
private abbrev B (X : Type) := (Over.star X).obj ℤ
private abbrev fiber {X : Type} : (B X).left ⟶ ℤ := Limits.prod.snd
private def twice : ℤ ⟶ ℤ := ↾fun n ↦ n * 2

private def linear : M ⟶ M := ModuleObjCat.Hom.ofPointLaws twice
  (by
    intro A x y
    apply ConcreteCategory.hom_ext
    intro a
    exact Int.add_mul (x a) (y a) 2)
  (by
    intro A scalar x
    apply ConcreteCategory.hom_ext
    intro a
    exact Int.mul_assoc (scalar a) (x a) 2)

private def original : K (Fin 3) ⟶ K (Fin 3) :=
  ((Over.star (Fin 3)).mapModuleObj r).map linear

private theorem original_read : original.hom.left ≫ fiber = fiber ≫ twice :=
  Limits.prod.map_snd (𝟙 (Fin 3)) twice

private def conjugate {X Y : Type} (a : X ⟶ Y) (h : B Y ⟶ B Y) : B X ⟶ B X :=
  (Over.constantModulePullbackIso a R M).2.inv.hom ≫
    (Over.pullback a).map h ≫ (Over.constantModulePullbackIso a R M).2.hom.hom

private theorem conjugate_read {X Y : Type} (a : X ⟶ Y) (h : B Y ⟶ B Y)
    (hp : h.left ≫ fiber = fiber ≫ twice) : (conjugate a h).left ≫ fiber = fiber ≫ twice := by
  let left := ((Over.starPullbackIsoStar a).inv.app ℤ).left
  let right := ((Over.starPullbackIsoStar a).hom.app ℤ).left
  let map := ((Over.pullback a).map h).left
  have readRight : right ≫ (fiber : (B X).left ⟶ ℤ) = pullback.fst (B Y).hom a ≫ fiber :=
    starPullbackIsoStar_hom_app_left_snd a ℤ
  have readMap : map ≫ pullback.fst (B Y).hom a = pullback.fst (B Y).hom a ≫ h.left :=
    DependentBeckChevalley.overPullbackMap_fst h
  have readLeft : left ≫ pullback.fst (B Y).hom a ≫ fiber = (fiber : (B X).left ⟶ ℤ) :=
    starPullbackIsoStar_inv_app_left_fst_snd a ℤ
  change (left ≫ map ≫ right) ≫ (fiber : (B X).left ⟶ ℤ) = fiber ≫ twice
  calc
    _ = left ≫ map ≫ right ≫ (fiber : (B X).left ⟶ ℤ) := by simp only [Category.assoc]
    _ = left ≫ map ≫ pullback.fst (B Y).hom a ≫ fiber :=
      congrArg (fun q ↦ left ≫ map ≫ q) readRight
    _ = left ≫ pullback.fst (B Y).hom a ≫ h.left ≫ fiber :=
      congrArg (left ≫ ·) ((reassoc_of% readMap) (fiber : (B Y).left ⟶ ℤ))
    _ = _ := by
      rw [hp, reassoc_of% readLeft]

private def input : PUnit ⟶ (B (Fin 3)).left :=
  Limits.prod.lift (↾fun _ ↦ (0 : Fin 3)) (↾fun _ ↦ (5 : ℤ))

-- The direct and the successive linear maps use the original conjugating isomorphisms.
example : (input ≫ (conjugate (f ≫ g) original.hom).left ≫ fiber) PUnit.unit = (10 : ℤ) ∧
    (input ≫ (conjugate f (conjugate g original.hom)).left ≫ fiber) PUnit.unit = (10 : ℤ) := by
  have direct := conjugate_read (f ≫ g) original.hom original_read
  have step := conjugate_read f (conjugate g original.hom) (conjugate_read g _ original_read)
  have pointRead : input ≫ (fiber : (B (Fin 3)).left ⟶ ℤ) ≫ twice = (↾fun _ : PUnit ↦ (10 : ℤ)) :=
    Limits.prod.lift_snd_assoc (↾fun _ : PUnit ↦ (0 : Fin 3)) (↾fun _ : PUnit ↦ (5 : ℤ)) twice
  rw [direct, step, pointRead]
  exact ⟨rfl, rfl⟩

private abbrev Cfg := (Over.pullback (f ≫ g)).obj (B (Fin 3))
private def scalarPoint : PUnit ⟶ Cfg.left :=
  pullback.lift (Limits.prod.lift ((↾fun _ : PUnit ↦ (0 : Fin 3)) ≫ f ≫ g)
      (↾fun _ : PUnit ↦ (3 : ℤ))) (↾fun _ : PUnit ↦ (0 : Fin 3)) (by
    let a : PUnit ⟶ Fin 3 := (↾fun _ : PUnit ↦ (0 : Fin 3)) ≫ f ≫ g
    let b : PUnit ⟶ ℤ := ↾fun _ ↦ 3
    exact (congrArg (fun p : (B (Fin 3)).left ⟶ Fin 3 ↦ Limits.prod.lift a b ≫ p)
      (Over.star_obj_hom (Fin 3) ℤ)).trans (Limits.prod.lift_fst a b))

private def scalarDirect : Cfg ⟶ B (Fin 3) :=
  (Over.constantModulePullbackIso (f ≫ g) R M).1.hom.hom
private def scalarPasted : Cfg ⟶ B (Fin 3) :=
  (Over.pullbackComp f g).hom.app (B (Fin 3)) ≫
    (Over.pullback f).map (Over.constantModulePullbackIso g R M).1.hom.hom ≫
      (Over.constantModulePullbackIso f R M).1.hom.hom

private theorem scalar_pasted_project : scalarPasted.left ≫ fiber =
    pullback.fst (B (Fin 3)).hom (f ≫ g) ≫ fiber := by
  let middle : (Over.pullback g).obj (B (Fin 3)) ⟶ B Bool :=
    (Over.constantModulePullbackIso g R M).1.hom.hom
  let last : (Over.pullback f).obj (B Bool) ⟶ B (Fin 3) :=
    (Over.constantModulePullbackIso f R M).1.hom.hom
  let comp := (Over.pullbackComp f g).hom.app (B (Fin 3))
  have lastRead : last.left ≫ fiber = pullback.fst (B Bool).hom f ≫ fiber :=
    starPullbackIsoStar_hom_app_left_snd f ℤ
  have midRead : middle.left ≫ fiber = pullback.fst (B (Fin 3)).hom g ≫ fiber :=
    starPullbackIsoStar_hom_app_left_snd g ℤ
  have mapRead : ((Over.pullback f).map middle).left ≫ pullback.fst (B Bool).hom f =
      pullback.fst ((Over.pullback g).obj (B (Fin 3))).hom f ≫ middle.left :=
    DependentBeckChevalley.overPullbackMap_fst middle
  have compRead : comp.left ≫ pullback.fst ((Over.pullback g).obj (B (Fin 3))).hom f ≫
      pullback.fst (B (Fin 3)).hom g = pullback.fst (B (Fin 3)).hom (f ≫ g) :=
    Over.pullbackComp_hom_app_fst_fst f g (B (Fin 3))
  change (comp.left ≫ ((Over.pullback f).map middle).left ≫ last.left) ≫ fiber = _
  simp only [Category.assoc]
  rw [lastRead, reassoc_of% mapRead, midRead, reassoc_of% compRead]

example : (scalarPoint ≫ scalarDirect.left ≫ fiber) PUnit.unit = (3 : ℤ) ∧
    (scalarPoint ≫ scalarPasted.left ≫ fiber) PUnit.unit = (3 : ℤ) := by
  have direct : scalarDirect.left ≫ fiber = pullback.fst (B (Fin 3)).hom (f ≫ g) ≫ fiber :=
    starPullbackIsoStar_hom_app_left_snd (f ≫ g) ℤ
  have pointFst : scalarPoint ≫ pullback.fst (B (Fin 3)).hom (f ≫ g) =
      Limits.prod.lift ((↾fun _ : PUnit ↦ (0 : Fin 3)) ≫ f ≫ g) (↾fun _ : PUnit ↦ (3 : ℤ)) :=
    pullback.lift_fst _ _ _
  have pointRead : scalarPoint ≫ pullback.fst (B (Fin 3)).hom (f ≫ g) ≫ fiber =
      (↾fun _ : PUnit ↦ (3 : ℤ)) :=
    ((reassoc_of% pointFst) (fiber : (B (Fin 3)).left ⟶ ℤ)).trans (Limits.prod.lift_snd _ _)
  rw [direct, scalar_pasted_project, pointRead]
  exact ⟨rfl, rfl⟩

example : (input ≫ (conjugate (f ≫ g) original.hom).left ≫ (B (Fin 3)).hom) PUnit.unit =
    (0 : Fin 3) ∧
    (input ≫ (conjugate f (conjugate g original.hom)).left ≫ (B (Fin 3)).hom) PUnit.unit =
      (0 : Fin 3) := by
  have base : input ≫ (B (Fin 3)).hom = (↾fun _ : PUnit ↦ (0 : Fin 3)) :=
    (congrArg (fun p : (B (Fin 3)).left ⟶ Fin 3 ↦ input ≫ p)
      (Over.star_obj_hom (Fin 3) ℤ)).trans (Limits.prod.lift_fst _ _)
  rw [Over.w (conjugate (f ≫ g) original.hom),
    Over.w (conjugate f (conjugate g original.hom)), base]
  exact ⟨rfl, rfl⟩

example : (scalarPoint ≫ scalarDirect.left ≫ (B (Fin 3)).hom) PUnit.unit = (0 : Fin 3) ∧
    (scalarPoint ≫ scalarPasted.left ≫ (B (Fin 3)).hom) PUnit.unit = (0 : Fin 3) := by
  have base : scalarPoint ≫ Cfg.hom = (↾fun _ : PUnit ↦ (0 : Fin 3)) :=
    pullback.lift_snd _ _ _
  rw [Over.w scalarDirect, Over.w scalarPasted, base]
  exact ⟨rfl, rfl⟩

end ConstantSliceModuleCompositionTest
