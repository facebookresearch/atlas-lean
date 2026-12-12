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

/-! The pulled-back and constant actions can be evaluated separately on nonzero fibers. -/

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj MonObj AddMonObj RingObj ModObj ModuleObj

namespace ConstantSliceModuleBaseChangeTest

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
private abbrev S := Over.star Bool
private abbrev T := Over.star (Fin 3)
private abbrev P := Over.pullback f
private abbrev R : CommRingObjCat Type := ⟨ℤ⟩
private abbrev r := (CommRingObjCat.forget₂RingObjCat Type).obj R
private abbrev M := ModuleObjCat.regular r.X
private abbrev RY := S.mapCommRingObj.obj R
private abbrev rY := (CommRingObjCat.forget₂RingObjCat (Over Bool)).obj RY
private abbrev R1 := P.mapCommRingObj.obj RY
private abbrev R2 := T.mapCommRingObj.obj R
private abbrev M1 : ModuleObjCat R1.X := (P.mapModuleObj rY).obj ((S.mapModuleObj r).obj M)
private abbrev M2 : ModuleObjCat R2.X := (T.mapModuleObj r).obj M

private abbrev comp := Over.constantModulePullbackIso f R M
private def scalarComparison : P.obj (S.obj ℤ) ⟶ T.obj ℤ := comp.1.hom.hom
private def moduleComparison : P.obj (S.obj ℤ) ⟶ T.obj ℤ := comp.2.hom.hom

private def scalar : Bool ⟶ ℤ := ↾fun b ↦ if b then 3 else 2
private def value : Bool ⟶ ℤ := ↾fun b ↦ if b then 5 else 4
private def ambientAction : Bool ⟶ ℤ := lift scalar value ≫ γ[r.X,M.X]

private def sourcePath : P.obj (S.obj Bool) ⟶ T.obj ℤ :=
  lift (P.map (S.map scalar)) (P.map (S.map value)) ≫ γ[R1.X,M1.X] ≫ moduleComparison
private def targetPath : T.obj Bool ⟶ T.obj ℤ :=
  lift (T.map scalar) (T.map value) ≫ γ[R2.X,M2.X]

private theorem sourceAction :
    lift (P.map (S.map scalar)) (P.map (S.map value)) ≫ γ[R1.X,M1.X] =
      P.map (S.map ambientAction) := by
  change lift (P.map (S.map scalar)) (P.map (S.map value)) ≫
    (Functor.LaxMonoidal.μ P _ _ ≫ P.map (Functor.LaxMonoidal.μ S _ _ ≫
      S.map γ[r.X,M.X])) = _
  rw [Functor.Monoidal.lift_μ_assoc, ← Functor.map_comp, Functor.Monoidal.lift_μ_assoc]
  exact congrArg P.map (S.map_comp (lift scalar value) (γ[r.X,M.X] : ℤ ⊗ ℤ ⟶ ℤ)).symm

private theorem targetAction : targetPath = T.map ambientAction := by
  change lift (T.map scalar) (T.map value) ≫
    (Functor.LaxMonoidal.μ T _ _ ≫ T.map γ[r.X,M.X]) = _
  rw [Functor.Monoidal.lift_μ_assoc]
  exact (T.map_comp (lift scalar value) (γ[r.X,M.X] : ℤ ⊗ ℤ ⟶ ℤ)).symm

private def point (label : Fin 3) (b : Bool) : PUnit ⟶ (P.obj (S.obj Bool)).left :=
  pullback.lift (Limits.prod.lift ((↾fun _ ↦ label) ≫ f) (↾fun _ ↦ b))
    (↾fun _ ↦ label) (by
      let first := (↾fun _ : PUnit ↦ label) ≫ f
      let second : PUnit ⟶ Bool := ↾fun _ ↦ b
      exact (congrArg (fun projection : (S.obj Bool).left ⟶ Bool ↦
        Limits.prod.lift first second ≫ projection) (Over.star_obj_hom Bool Bool)).trans
        (Limits.prod.lift_fst first second))

private def targetPoint (label : Fin 3) (b : Bool) : PUnit ⟶ (T.obj Bool).left :=
  Limits.prod.lift (↾fun _ ↦ label) (↾fun _ ↦ b)

private theorem sourceRead (label : Fin 3) (b : Bool) (q : Bool ⟶ ℤ)
    (k : P.obj (S.obj ℤ) ⟶ T.obj ℤ) (hk : k = (Over.starPullbackIsoStar f).hom.app ℤ) :
    point label b ≫ (P.map (S.map q) ≫ k).left ≫ Limits.prod.snd = (↾fun _ ↦ q b) := by
  rw [hk]
  have comp_fst := starPullbackIsoStar_hom_app_left_snd f ℤ
  have map_fst : (P.map (S.map q)).left ≫ pullback.fst (S.obj ℤ).hom f =
      pullback.fst (S.obj Bool).hom f ≫ (S.map q).left := pullback.lift_fst _ _ _
  have map_snd : (S.map q).left ≫ Limits.prod.snd = Limits.prod.snd ≫ q :=
    Limits.prod.map_snd (𝟙 Bool) q
  have point_fst : point label b ≫ pullback.fst (S.obj Bool).hom f =
      Limits.prod.lift ((↾fun _ : PUnit ↦ label) ≫ f) (↾fun _ : PUnit ↦ b) :=
    pullback.lift_fst _ _ _
  have h := (reassoc_of% map_fst) (Limits.prod.snd : (S.obj ℤ).left ⟶ ℤ)
  let p := point label b
  let c := ((Over.starPullbackIsoStar f).hom.app ℤ).left
  let proj : (T.obj ℤ).left ⟶ ℤ := Limits.prod.snd
  simp only [Over.comp_left]
  calc
    _ = p ≫ (P.map (S.map q)).left ≫ c ≫ proj :=
      congrArg (p ≫ ·) (Category.assoc _ _ _)
    _ = p ≫ (P.map (S.map q)).left ≫ pullback.fst (S.obj ℤ).hom f ≫ Limits.prod.snd :=
      congrArg (fun t ↦ p ≫ (P.map (S.map q)).left ≫ t) comp_fst
    _ = p ≫ pullback.fst (S.obj Bool).hom f ≫ Limits.prod.snd ≫ q :=
      (congrArg (p ≫ ·) h).trans (congrArg (fun t ↦ p ≫ pullback.fst (S.obj Bool).hom f ≫ t)
        map_snd)
    _ = _ := by
      rw [(reassoc_of% point_fst)]
      exact Limits.prod.lift_snd_assoc ((↾fun _ : PUnit ↦ label) ≫ f) (↾fun _ : PUnit ↦ b) q

private theorem targetRead (label : Fin 3) (b : Bool) (q : Bool ⟶ ℤ) :
    targetPoint label b ≫ (T.map q).left ≫ Limits.prod.snd = (↾fun _ ↦ q b) := by
  have mapSnd : (T.map q).left ≫ (Limits.prod.snd : (T.obj ℤ).left ⟶ ℤ) =
      (Limits.prod.snd : (T.obj Bool).left ⟶ Bool) ≫ q :=
    Limits.prod.map_snd (𝟙 (Fin 3)) q
  have pointSnd : targetPoint label b ≫ (Limits.prod.snd : (T.obj Bool).left ⟶ Bool) =
      (↾fun _ : PUnit ↦ b) :=
    Limits.prod.lift_snd (↾fun _ : PUnit ↦ label) (↾fun _ : PUnit ↦ b)
  exact (congrArg (targetPoint label b ≫ ·) mapSnd).trans ((reassoc_of% pointSnd) q)

example : (point 2 true ≫ (P.map (S.map scalar) ≫ scalarComparison).left ≫
    Limits.prod.snd) PUnit.unit = (3 : ℤ) := by
  rw [sourceRead (k := scalarComparison) (hk := rfl)]
  rfl

example : (point 2 true ≫ sourcePath.left ≫ Limits.prod.snd) PUnit.unit = (15 : ℤ) ∧
    (point 0 false ≫ sourcePath.left ≫ Limits.prod.snd) PUnit.unit = (8 : ℤ) := by
  rw [show sourcePath = P.map (S.map ambientAction) ≫ moduleComparison by
    exact (reassoc_of% sourceAction) moduleComparison]
  rw [sourceRead (k := moduleComparison) (hk := rfl),
    sourceRead (k := moduleComparison) (hk := rfl)]
  exact ⟨rfl, rfl⟩

example : (targetPoint 2 true ≫ targetPath.left ≫ Limits.prod.snd) PUnit.unit = (15 : ℤ) ∧
    (targetPoint 0 false ≫ targetPath.left ≫ Limits.prod.snd) PUnit.unit = (8 : ℤ) := by
  rw [targetAction, targetRead, targetRead]
  exact ⟨rfl, rfl⟩

example : (point 2 true ≫ sourcePath.left ≫ (T.obj ℤ).hom) PUnit.unit = (2 : Fin 3) ∧
    (targetPoint 0 false ≫ targetPath.left ≫ (T.obj ℤ).hom) PUnit.unit = (0 : Fin 3) := by
  rw [Over.w sourcePath, Over.w targetPath]
  have leftBase : point 2 true ≫ (P.obj (S.obj Bool)).hom = (↾fun _ : PUnit ↦ (2 : Fin 3)) :=
    pullback.lift_snd _ _ _
  have rightBase : targetPoint 0 false ≫ (T.obj Bool).hom = (↾fun _ : PUnit ↦ (0 : Fin 3)) := by
    exact (congrArg (fun projection : (T.obj Bool).left ⟶ Fin 3 ↦
      targetPoint 0 false ≫ projection) (Over.star_obj_hom (Fin 3) Bool)).trans
      (Limits.prod.lift_fst _ _)
  rw [leftBase, rightBase]
  exact ⟨rfl, rfl⟩

private def targetOfSource : P.obj (S.obj Bool) ⟶ T.obj ℤ :=
  lift (P.map (S.map scalar) ≫ scalarComparison) (P.map (S.map value) ≫ moduleComparison) ≫
    γ[R2.X,M2.X]

private abbrev probeComparison := (Over.starPullbackIsoStar f).hom.app Bool

private theorem targetOfSource_eq : targetOfSource = probeComparison ≫ targetPath := by
  have hs : P.map (S.map scalar) ≫ scalarComparison = probeComparison ≫ T.map scalar :=
    (Over.starPullbackIsoStar f).hom.naturality scalar
  have hv : P.map (S.map value) ≫ moduleComparison = probeComparison ≫ T.map value :=
    (Over.starPullbackIsoStar f).hom.naturality value
  unfold targetOfSource targetPath
  rw [hs, hv, ← comp_lift]
  exact Category.assoc probeComparison (lift (T.map scalar) (T.map value)) γ[R2.X,M2.X]

private theorem probeComparison_read (label : Fin 3) (b : Bool) :
    point label b ≫ probeComparison.left = targetPoint label b := by
  have hbase : probeComparison.left ≫ (Limits.prod.fst : Fin 3 ⨯ Bool ⟶ Fin 3) =
      pullback.snd (S.obj Bool).hom f :=
    (congrArg (fun projection : (T.obj Bool).left ⟶ Fin 3 ↦ probeComparison.left ≫ projection)
      (Over.star_obj_hom (Fin 3) Bool)).symm.trans (Over.w probeComparison)
  let basePoint : PUnit ⟶ Fin 3 := ↾fun _ ↦ label
  let fiberPoint : PUnit ⟶ Bool := ↾fun _ ↦ b
  let targetBase : (T.obj Bool).left ⟶ Fin 3 := Limits.prod.fst
  let targetFiber : (T.obj Bool).left ⟶ Bool := Limits.prod.snd
  let sourceFiber : (S.obj Bool).left ⟶ Bool := Limits.prod.snd
  have hsnd : probeComparison.left ≫ targetFiber =
      pullback.fst (S.obj Bool).hom f ≫ sourceFiber :=
    starPullbackIsoStar_hom_app_left_snd f Bool
  have pointBase : point label b ≫ pullback.snd (S.obj Bool).hom f = basePoint :=
    pullback.lift_snd _ _ _
  have pointCarrier : point label b ≫ pullback.fst (S.obj Bool).hom f =
      Limits.prod.lift (basePoint ≫ f) fiberPoint :=
    pullback.lift_fst _ _ _
  have oldFiber : (Limits.prod.lift (basePoint ≫ f) fiberPoint : PUnit ⟶ (S.obj Bool).left) ≫
      sourceFiber = fiberPoint := Limits.prod.lift_snd (basePoint ≫ f) fiberPoint
  have targetPointBase : targetPoint label b ≫ targetBase = basePoint :=
    Limits.prod.lift_fst basePoint fiberPoint
  have targetPointFiber : targetPoint label b ≫ targetFiber = fiberPoint :=
    Limits.prod.lift_snd basePoint fiberPoint
  apply Limits.prod.hom_ext
  · exact (Category.assoc (point label b) probeComparison.left targetBase).trans
      ((congrArg (point label b ≫ ·) hbase).trans (pointBase.trans targetPointBase.symm))
  · exact (Category.assoc (point label b) probeComparison.left targetFiber).trans
      ((congrArg (point label b ≫ ·) hsnd).trans
        (((reassoc_of% pointCarrier) sourceFiber).trans (oldFiber.trans targetPointFiber.symm)))

example : (point 2 true ≫ targetOfSource.left ≫ Limits.prod.snd) PUnit.unit = (15 : ℤ) ∧
    (point 0 false ≫ targetOfSource.left ≫ Limits.prod.snd) PUnit.unit = (8 : ℤ) := by
  have read (label : Fin 3) (b : Bool) :
      point label b ≫ targetOfSource.left ≫ Limits.prod.snd = (↾fun _ ↦ ambientAction b) := by
    rw [targetOfSource_eq, Over.comp_left]
    let proj : (T.obj ℤ).left ⟶ ℤ := Limits.prod.snd
    calc
      _ = point label b ≫ probeComparison.left ≫ targetPath.left ≫ proj :=
        congrArg (point label b ≫ ·) (Category.assoc _ _ _)
      _ = targetPoint label b ≫ targetPath.left ≫ proj :=
        (reassoc_of% (probeComparison_read label b)) (targetPath.left ≫ proj)
      _ = _ := by
        rw [targetAction]
        exact targetRead label b ambientAction
  rw [read, read]
  exact ⟨rfl, rfl⟩

end ConstantSliceModuleBaseChangeTest
