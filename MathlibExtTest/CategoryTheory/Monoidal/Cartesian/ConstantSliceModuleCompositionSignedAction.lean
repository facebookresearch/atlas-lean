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

/-!
The scalar and vector vary independently with the old base label. Their original direct and
successive comparisons feed the actual constant-module action over the new base.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj MonObj AddMonObj RingObj ModObj ModuleObj

namespace ConstantSliceModuleSignedActionTest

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
private abbrev U := Over.star (Fin 3)
private abbrev D := Over.pullback (f ≫ g)
private abbrev P := Over.pullback f
private abbrev Q := Over.pullback g
private abbrev B (X : Type) := (Over.star X).obj ℤ
private abbrev fiber {X : Type} : (B X).left ⟶ ℤ := Limits.prod.snd
private abbrev Cfg := D.obj (B (Fin 3))
private abbrev Probe := D.obj (U.obj (Fin 3))
private abbrev targetRing := U.mapCommRingObj.obj R
private abbrev targetModule := (U.mapModuleObj r).obj M

local instance : ModObj targetRing.X targetModule.X := targetModule.moduleObj.toModObj

private def scalar : Fin 3 ⟶ ℤ := ↾fun i ↦ if i = 2 then -3 else if i = 1 then 5 else 11
private def vector : Fin 3 ⟶ ℤ := ↾fun i ↦ if i = 2 then 7 else if i = 1 then -2 else 13
private def ambientAction : Fin 3 ⟶ ℤ := lift scalar vector ≫ γ[r.X,M.X]

private def directScalar : Cfg ⟶ B (Fin 3) := (Over.constantModulePullbackIso (f ≫ g) R M).1.hom.hom
private def directModule : Cfg ⟶ B (Fin 3) := (Over.constantModulePullbackIso (f ≫ g) R M).2.hom.hom

private def paste (middle : Q.obj (B (Fin 3)) ⟶ B Bool) (last : P.obj (B Bool) ⟶ B (Fin 3)) :
    Cfg ⟶ B (Fin 3) := (Over.pullbackComp f g).hom.app (B (Fin 3)) ≫ P.map middle ≫ last

private def successiveScalar : Cfg ⟶ B (Fin 3) :=
  paste (Over.constantModulePullbackIso g R M).1.hom.hom
    (Over.constantModulePullbackIso f R M).1.hom.hom
private def successiveModule : Cfg ⟶ B (Fin 3) :=
  paste (Over.constantModulePullbackIso g R M).2.hom.hom
    (Over.constantModulePullbackIso f R M).2.hom.hom

private def point (label : Fin 3) : PUnit ⟶ Probe.left :=
  let x : PUnit ⟶ Fin 3 := ↾fun _ ↦ label
  let z := x ≫ f ≫ g
  pullback.lift (Limits.prod.lift z z) x (by
    exact (congrArg (fun p : (U.obj (Fin 3)).left ⟶ Fin 3 ↦ Limits.prod.lift z z ≫ p)
      (Over.star_obj_hom (Fin 3) (Fin 3))).trans (Limits.prod.lift_fst z z))

private theorem paste_fiber (middle : Q.obj (B (Fin 3)) ⟶ B Bool)
    (last : P.obj (B Bool) ⟶ B (Fin 3))
    (hm : middle.left ≫ fiber = pullback.fst (B (Fin 3)).hom g ≫ fiber)
    (hl : last.left ≫ fiber = pullback.fst (B Bool).hom f ≫ fiber) :
    (paste middle last).left ≫ fiber = pullback.fst (B (Fin 3)).hom (f ≫ g) ≫ fiber := by
  have mapped : (P.map middle).left ≫ pullback.fst (B Bool).hom f =
      pullback.fst (Q.obj (B (Fin 3))).hom f ≫ middle.left :=
    DependentBeckChevalley.overPullbackMap_fst middle
  have oldBase : ((Over.pullbackComp f g).hom.app (B (Fin 3))).left ≫
      pullback.fst (Q.obj (B (Fin 3))).hom f ≫ pullback.fst (B (Fin 3)).hom g =
      pullback.fst (B (Fin 3)).hom (f ≫ g) := Over.pullbackComp_hom_app_fst_fst f g (B (Fin 3))
  change (((Over.pullbackComp f g).hom.app (B (Fin 3)) ≫ P.map middle ≫ last)).left ≫ fiber = _
  simp only [Over.comp_left, Category.assoc]
  rw [hl, reassoc_of% mapped, hm, reassoc_of% oldBase]

private abbrev probeComparison : Probe ⟶ U.obj (Fin 3) :=
  (Over.starPullbackIsoStar (f ≫ g)).hom.app (Fin 3)

private theorem compare_input (k : Cfg ⟶ B (Fin 3))
    (hk : k.left ≫ fiber = pullback.fst (B (Fin 3)).hom (f ≫ g) ≫ fiber)
    (q : Fin 3 ⟶ ℤ) : D.map (U.map q) ≫ k = probeComparison ≫ U.map q := by
  apply Over.OverMorphism.ext
  apply Limits.prod.hom_ext
  · rw [← Over.star_obj_hom (Fin 3) ℤ]
    exact (Over.w (D.map (U.map q) ≫ k)).trans (Over.w (probeComparison ≫ U.map q)).symm
  · have hf : (D.map (U.map q)).left ≫ pullback.fst (B (Fin 3)).hom (f ≫ g) =
        pullback.fst (U.obj (Fin 3)).hom (f ≫ g) ≫ (U.map q).left :=
      DependentBeckChevalley.overPullbackMap_fst (U.map q)
    have hq : (U.map q).left ≫ fiber = Limits.prod.snd ≫ q := Limits.prod.map_snd (𝟙 _) q
    have hp : probeComparison.left ≫ (Limits.prod.snd : (U.obj (Fin 3)).left ⟶ Fin 3) =
        pullback.fst (U.obj (Fin 3)).hom (f ≫ g) ≫ Limits.prod.snd :=
      starPullbackIsoStar_hom_app_left_snd (f ≫ g) (Fin 3)
    change ((D.map (U.map q)).left ≫ k.left) ≫ fiber =
      (probeComparison.left ≫ (U.map q).left) ≫ fiber
    rw [Category.assoc, Category.assoc, hk, reassoc_of% hf, hq]
    exact ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun p : Probe.left ⟶ Fin 3 ↦ p ≫ q) hp).trans (Category.assoc _ _ _))).symm

private def sliceAction : B (Fin 3) ⊗ B (Fin 3) ⟶ B (Fin 3) := γ[targetRing.X,targetModule.X]

private def actionOf (s v : Cfg ⟶ B (Fin 3)) : Probe ⟶ B (Fin 3) :=
  lift (D.map (U.map scalar) ≫ s) (D.map (U.map vector) ≫ v) ≫ sliceAction

private theorem action_fiber (s v : Cfg ⟶ B (Fin 3))
    (hs : s.left ≫ fiber = pullback.fst (B (Fin 3)).hom (f ≫ g) ≫ fiber)
    (hv : v.left ≫ fiber = pullback.fst (B (Fin 3)).hom (f ≫ g) ≫ fiber) :
    (actionOf s v).left ≫ fiber =
      pullback.fst (U.obj (Fin 3)).hom (f ≫ g) ≫ Limits.prod.snd ≫ ambientAction := by
  have hact : lift (U.map scalar) (U.map vector) ≫ sliceAction = U.map ambientAction := by
    change lift (U.map scalar) (U.map vector) ≫
      (Functor.LaxMonoidal.μ U _ _ ≫ U.map γ[r.X,M.X]) = _
    rw [Functor.Monoidal.lift_μ_assoc]
    exact (U.map_comp (lift scalar vector) (γ[r.X,M.X] : ℤ ⊗ ℤ ⟶ ℤ)).symm
  let probeFiber : (U.obj (Fin 3)).left ⟶ Fin 3 := Limits.prod.snd
  have hp : probeComparison.left ≫ probeFiber =
      pullback.fst (U.obj (Fin 3)).hom (f ≫ g) ≫ probeFiber :=
    starPullbackIsoStar_hom_app_left_snd (f ≫ g) (Fin 3)
  have ha : (U.map ambientAction).left ≫ fiber = probeFiber ≫ ambientAction :=
    Limits.prod.map_snd (𝟙 _) ambientAction
  have step : actionOf s v = probeComparison ≫ U.map ambientAction := by
    unfold actionOf
    rw [compare_input s hs, compare_input v hv, ← comp_lift, Category.assoc, hact]
  rw [step]
  change (probeComparison.left ≫ (U.map ambientAction).left) ≫ fiber = _
  rw [Category.assoc, ha]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun q : Probe.left ⟶ Fin 3 ↦ q ≫ ambientAction) hp).trans
      (Category.assoc _ _ _))

private def readAt (route : Probe ⟶ B (Fin 3)) (label : Fin 3) : ℤ × Fin 3 :=
  ((point label ≫ route.left ≫ fiber) PUnit.unit,
    (point label ≫ route.left ≫ (B (Fin 3)).hom) PUnit.unit)

private theorem read_action (s v : Cfg ⟶ B (Fin 3))
    (hs : s.left ≫ fiber = pullback.fst (B (Fin 3)).hom (f ≫ g) ≫ fiber)
    (hv : v.left ≫ fiber = pullback.fst (B (Fin 3)).hom (f ≫ g) ≫ fiber) (label : Fin 3) :
    readAt (actionOf s v) label = (ambientAction ((f ≫ g) label), label) := by
  let x : PUnit ⟶ Fin 3 := ↾fun _ ↦ label
  let z := x ≫ f ≫ g
  have first : point label ≫ pullback.fst (U.obj (Fin 3)).hom (f ≫ g) = Limits.prod.lift z z :=
    pullback.lift_fst _ _ _
  have second : point label ≫ Probe.hom = x := pullback.lift_snd _ _ _
  apply Prod.ext
  · change (point label ≫ (actionOf s v).left ≫ fiber) PUnit.unit = _
    rw [action_fiber s v hs hv, reassoc_of% first]
    exact congrArg (fun h : PUnit ⟶ ℤ ↦ h PUnit.unit)
      (Limits.prod.lift_snd_assoc z z ambientAction)
  · change (point label ≫ (actionOf s v).left ≫ (B (Fin 3)).hom) PUnit.unit = _
    rw [Over.w, second]
    rfl

example : readAt (actionOf directScalar directModule) 0 = (-21, 0) ∧
    readAt (actionOf directScalar directModule) 1 = (-10, 1) := by
  have scalarFiber : directScalar.left ≫ fiber = pullback.fst (B (Fin 3)).hom (f ≫ g) ≫ fiber :=
    starPullbackIsoStar_hom_app_left_snd (f ≫ g) ℤ
  have moduleFiber : directModule.left ≫ fiber = pullback.fst (B (Fin 3)).hom (f ≫ g) ≫ fiber :=
    starPullbackIsoStar_hom_app_left_snd (f ≫ g) ℤ
  exact ⟨(read_action _ _ scalarFiber moduleFiber 0).trans rfl,
    (read_action _ _ scalarFiber moduleFiber 1).trans rfl⟩

example : readAt (actionOf successiveScalar successiveModule) 0 = (-21, 0) ∧
    readAt (actionOf successiveScalar successiveModule) 1 = (-10, 1) := by
  have scalarFiber : successiveScalar.left ≫ fiber =
      pullback.fst (B (Fin 3)).hom (f ≫ g) ≫ fiber :=
    paste_fiber _ _ (starPullbackIsoStar_hom_app_left_snd g ℤ)
      (starPullbackIsoStar_hom_app_left_snd f ℤ)
  have moduleFiber : successiveModule.left ≫ fiber =
      pullback.fst (B (Fin 3)).hom (f ≫ g) ≫ fiber :=
    paste_fiber _ _ (starPullbackIsoStar_hom_app_left_snd g ℤ)
      (starPullbackIsoStar_hom_app_left_snd f ℤ)
  exact ⟨(read_action _ _ scalarFiber moduleFiber 0).trans rfl,
    (read_action _ _ scalarFiber moduleFiber 1).trans rfl⟩

end ConstantSliceModuleSignedActionTest
