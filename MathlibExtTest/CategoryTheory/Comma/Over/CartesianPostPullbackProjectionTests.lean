/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Comma.Over.CartesianPostPullback
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.Limits.Types.Limits

/-! The projection `Bool × - ⟶ Id` is Cartesian. On the slice comparison its
Boolean coordinate is retained in the base leg, not in the payload leg. -/

noncomputable section

open CategoryTheory Limits

namespace CartesianPostPullbackProjectionTest

private abbrev F : Type ⥤ Type := Types.binaryProductFunctor.obj Bool
private abbrev G := 𝟭 (Type : Type 1)

private instance : PreservesLimitsOfShape WalkingCospan F := by
  let := prod_preservesConnectedLimits (J := WalkingCospan) Bool
  exact preservesLimitsOfShape_of_natIso (Types.binaryProductIsoProd.app Bool).symm

private def projection : F ⟶ G where
  app X := ↾fun x : Bool × X ↦ x.2
  naturality _ _ _ := rfl

private theorem projection_cartesian : projection.Equifibered := by
  intro X Y arrow
  refine IsPullback.mk' (projection.naturality arrow) ?_ ?_
  · intro T first second sameTop sameBottom
    apply ConcreteCategory.hom_ext
    intro t
    have h₁ := ConcreteCategory.congr_hom sameTop t
    have h₂ := ConcreteCategory.congr_hom sameBottom t
    change ((first t).1, arrow (first t).2) = ((second t).1, arrow (second t).2) at h₁
    change (first t).2 = (second t).2 at h₂
    have tags : (first t).1 = (second t).1 :=
      congrArg (fun x : Bool × Y ↦ x.1) h₁
    exact Prod.ext tags h₂
  · intro T top bottom square
    refine ⟨↾fun t ↦ ((top t).1, bottom t), ?_, rfl⟩
    apply ConcreteCategory.hom_ext
    intro t
    have h := ConcreteCategory.congr_hom square t
    change (top t).2 = arrow (bottom t) at h
    change ((top t).1, arrow (bottom t)) = top t
    exact Prod.ext rfl h.symm

private def f : Fin 3 ⟶ Bool := ↾fun i ↦ i == 1
private def q : Fin 4 ⟶ Bool := ↾fun i ↦ i == 3
private abbrev E := (Over.pullback f).obj (Over.mk q)
private abbrev pulled := pullback (G.map E.hom) (projection.app (Fin 3))
private abbrev targetPayload := pullback.fst (G.map E.hom) (projection.app (Fin 3))
private abbrev targetBase := pullback.snd (G.map E.hom) (projection.app (Fin 3))
private abbrev comparison := ((Over.cartesianPostPullback projection projection_cartesian).1
  (Fin 3)).app E

private def value {X : Type} (x : X) : PUnit ⟶ X := ↾fun _ ↦ x

private def oldPoint (payload : Fin 4) (base : Fin 3) (h : q payload = f base) :
    PUnit ⟶ E.left :=
  pullback.lift (value payload) (value base) (ConcreteCategory.hom_ext _ _ fun _ ↦ h)

private def sourcePoint (tag : Bool) (payload : Fin 4) (base : Fin 3)
    (h : q payload = f base) : PUnit ⟶ F.obj E.left :=
  ↾fun t ↦ (tag, oldPoint payload base h t)

private def targetPoint (tag : Bool) (payload : Fin 4) (base : Fin 3)
    (h : q payload = f base) : PUnit ⟶ pulled :=
  pullback.lift (oldPoint payload base h) (value (tag, base)) (pullback.lift_snd _ _ _)

private theorem forwardRead (tag : Bool) (payload : Fin 4) (base : Fin 3)
    (h : q payload = f base) :
    let out := sourcePoint tag payload base h ≫ comparison.hom.left
    (out ≫ targetPayload ≫ pullback.fst q f) PUnit.unit = payload ∧
    (out ≫ targetPayload ≫ pullback.snd q f) PUnit.unit = base ∧
    (out ≫ targetBase) PUnit.unit = (tag, base) := by
  let inp := sourcePoint tag payload base h
  have first : comparison.hom.left ≫ pullback.fst (G.map E.hom) (projection.app (Fin 3)) =
      projection.app E.left := (projection_cartesian E.hom).flip.isoPullback_hom_fst
  have second : comparison.hom.left ≫ pullback.snd (G.map E.hom) (projection.app (Fin 3)) =
      F.map E.hom := (projection_cartesian E.hom).flip.isoPullback_hom_snd
  have inpFirst : inp ≫ projection.app E.left = oldPoint payload base h := rfl
  have p : oldPoint payload base h ≫ pullback.fst q f = value payload := pullback.lift_fst _ _ _
  have b : oldPoint payload base h ≫ pullback.snd q f = value base := pullback.lift_snd _ _ _
  have inpSecond : inp ≫ F.map E.hom = value (tag, base) := by
    apply ConcreteCategory.hom_ext
    intro t
    change (tag, (oldPoint payload base h ≫ pullback.snd q f) t) = (tag, base)
    exact congrArg (fun z : Fin 3 ↦ (tag, z)) (ConcreteCategory.congr_hom b t)
  have outFirst : (inp ≫ comparison.hom.left) ≫ targetPayload = oldPoint payload base h :=
    (Category.assoc _ _ _).trans ((congrArg (inp ≫ ·) first).trans inpFirst)
  have outSecond : (inp ≫ comparison.hom.left) ≫ targetBase = value (tag, base) :=
    (Category.assoc _ _ _).trans ((congrArg (inp ≫ ·) second).trans inpSecond)
  dsimp only
  change ((inp ≫ comparison.hom.left) ≫ targetPayload ≫ pullback.fst q f) PUnit.unit = _ ∧
    ((inp ≫ comparison.hom.left) ≫ targetPayload ≫ pullback.snd q f) PUnit.unit = _ ∧
    ((inp ≫ comparison.hom.left) ≫ targetBase) PUnit.unit = _
  exact ⟨ConcreteCategory.congr_hom (((reassoc_of% outFirst) _).trans p) PUnit.unit,
    ConcreteCategory.congr_hom (((reassoc_of% outFirst) _).trans b) PUnit.unit,
    ConcreteCategory.congr_hom outSecond PUnit.unit⟩

private theorem inverseRead (tag : Bool) (payload : Fin 4) (base : Fin 3)
    (h : q payload = f base) :
    let out := targetPoint tag payload base h ≫ comparison.inv.left
    (out ≫ projection.app E.left ≫ pullback.fst q f) PUnit.unit = payload ∧
    (out ≫ projection.app E.left ≫ pullback.snd q f) PUnit.unit = base ∧
    (out ≫ F.map E.hom) PUnit.unit = (tag, base) := by
  let inp := targetPoint tag payload base h
  have first : comparison.inv.left ≫ projection.app E.left =
      pullback.fst (G.map E.hom) (projection.app (Fin 3)) :=
    (projection_cartesian E.hom).flip.isoPullback_inv_fst
  have second : comparison.inv.left ≫ F.map E.hom =
      pullback.snd (G.map E.hom) (projection.app (Fin 3)) :=
    (projection_cartesian E.hom).flip.isoPullback_inv_snd
  have inpFirst : inp ≫ pullback.fst (G.map E.hom) (projection.app (Fin 3)) =
      oldPoint payload base h := pullback.lift_fst _ _ _
  have inpSecond : inp ≫ pullback.snd (G.map E.hom) (projection.app (Fin 3)) =
      value (tag, base) := pullback.lift_snd _ _ _
  have p : oldPoint payload base h ≫ pullback.fst q f = value payload := pullback.lift_fst _ _ _
  have b : oldPoint payload base h ≫ pullback.snd q f = value base := pullback.lift_snd _ _ _
  have outFirst : (inp ≫ comparison.inv.left) ≫ projection.app E.left =
      oldPoint payload base h :=
    (Category.assoc _ _ _).trans ((congrArg (inp ≫ ·) first).trans inpFirst)
  have outSecond : (inp ≫ comparison.inv.left) ≫ F.map E.hom = value (tag, base) :=
    (Category.assoc _ _ _).trans ((congrArg (inp ≫ ·) second).trans inpSecond)
  dsimp only
  change ((inp ≫ comparison.inv.left) ≫ projection.app E.left ≫ pullback.fst q f) PUnit.unit = _ ∧
    ((inp ≫ comparison.inv.left) ≫ projection.app E.left ≫ pullback.snd q f) PUnit.unit = _ ∧
    ((inp ≫ comparison.inv.left) ≫ F.map E.hom) PUnit.unit = _
  exact ⟨ConcreteCategory.congr_hom (((reassoc_of% outFirst) _).trans p) PUnit.unit,
    ConcreteCategory.congr_hom (((reassoc_of% outFirst) _).trans b) PUnit.unit,
    ConcreteCategory.congr_hom outSecond PUnit.unit⟩

example : f 0 = f 2 ∧ (0 : Fin 3) ≠ 2 := by decide

example :
    let out := sourcePoint true 2 0 rfl ≫ comparison.hom.left
    (out ≫ targetPayload ≫ pullback.fst q f) PUnit.unit = 2 ∧
    (out ≫ targetPayload ≫ pullback.snd q f) PUnit.unit = 0 ∧
    (out ≫ targetBase) PUnit.unit = (true, 0) := forwardRead true 2 0 rfl

example :
    let out := sourcePoint false 1 0 rfl ≫ comparison.hom.left
    (out ≫ targetPayload ≫ pullback.fst q f) PUnit.unit = 1 ∧
    (out ≫ targetPayload ≫ pullback.snd q f) PUnit.unit = 0 ∧
    (out ≫ targetBase) PUnit.unit = (false, 0) := forwardRead false 1 0 rfl

example :
    let out := targetPoint false 2 2 rfl ≫ comparison.inv.left
    (out ≫ projection.app E.left ≫ pullback.fst q f) PUnit.unit = 2 ∧
    (out ≫ projection.app E.left ≫ pullback.snd q f) PUnit.unit = 2 ∧
    (out ≫ F.map E.hom) PUnit.unit = (false, 2) := inverseRead false 2 2 rfl

example :
    let out := targetPoint true 1 2 rfl ≫ comparison.inv.left
    (out ≫ projection.app E.left ≫ pullback.fst q f) PUnit.unit = 1 ∧
    (out ≫ projection.app E.left ≫ pullback.snd q f) PUnit.unit = 2 ∧
    (out ≫ F.map E.hom) PUnit.unit = (true, 2) := inverseRead true 1 2 rfl

end CartesianPostPullbackProjectionTest
