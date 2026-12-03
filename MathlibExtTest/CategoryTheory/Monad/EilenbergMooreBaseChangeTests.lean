/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Monad.EilenbergMooreAdjointTriple
import MathlibExt.CategoryTheory.Monad.KleisliEilenbergMoore
import Mathlib.CategoryTheory.Monad.Types

/-!
Consumers constructing base-change data from primitive equations. Identity monads allow
arbitrary independently sized categories and carrier transformations. The `Option` example
uses a genuine universe-changing comparison between `Option (ULift X)` and `ULift (Option X)`.
-/

open CategoryTheory

universe v₁ v₂ v₃ u₁ u₂ u₃ w u

noncomputable section

namespace CategoryTheory.Monad

section IndependentCategories

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {E : Type u₃} [Category.{v₃} E]

private def identityMonadBaseChange (F : C ⥤ D) :
    StrongEMBaseChange (Monad.id C) (Monad.id D) F where
  comparison := (Functor.rightUnitor F ≪≫ (Functor.leftUnitor F).symm).hom
  unit_app := by simp [Monad.id]
  multiplication_app := by simp [Monad.id]
  comparison_isIso := (Functor.rightUnitor F ≪≫ (Functor.leftUnitor F).symm).isIso_hom

private def identityMonadTwoCell {F₁ F₂ : C ⥤ D} (α : F₁ ⟶ F₂) :
    EMBaseChange.TwoCell (identityMonadBaseChange F₁).toEMBaseChange
      (identityMonadBaseChange F₂).toEMBaseChange where
  carrier := α
  compatibility_app := by
    simp [identityMonadBaseChange, Monad.id]

-- The carrier transformation need not be invertible.
example {F₁ F₂ : C ⥤ D} (α : F₁ ⟶ F₂) :
    (identityMonadBaseChange F₁).lift ⟶ (identityMonadBaseChange F₂).lift :=
  (identityMonadTwoCell α).lift

example {F₁ F₂ : C ⥤ D} (α : F₁ ⟶ F₂) :
    (identityMonadBaseChange F₁).kleisliFunctor ⟶
      (identityMonadBaseChange F₂).kleisliFunctor :=
  StrongEMBaseChange.kleisliNatTrans _ _ (identityMonadTwoCell α)

-- Forward compatibility alone determines both algebra-isomorphism components.
example {F₁ F₂ : C ⥤ D} (e : F₁ ≅ F₂) (A : (Monad.id C).Algebra) :
    ((EMBaseChange.TwoCell.liftIso e (identityMonadTwoCell e.hom).compatibility_app).hom.app
      A).f = e.hom.app A.A := rfl

example {F₁ F₂ : C ⥤ D} (e : F₁ ≅ F₂) (A : (Monad.id C).Algebra) :
    (Monad.id D).forget.map
      ((EMBaseChange.TwoCell.liftIso e (identityMonadTwoCell e.hom).compatibility_app).inv.app
        A) = e.inv.app A.A := rfl

-- The inverse Kleisli component is the pure image of the inverse carrier map.
example {F₁ F₂ : C ⥤ D} (e : F₁ ≅ F₂) (X : Kleisli (Monad.id C)) :
    (StrongEMBaseChange.kleisliNatIso (identityMonadBaseChange F₁)
      (identityMonadBaseChange F₂) e (identityMonadTwoCell e.hom).compatibility_app).hom.app X =
        (Kleisli.Adjunction.toKleisli (Monad.id D)).map (e.hom.app X.of) := rfl

example {F₁ F₂ : C ⥤ D} (e : F₁ ≅ F₂) (X : Kleisli (Monad.id C)) :
    (StrongEMBaseChange.kleisliNatIso (identityMonadBaseChange F₁)
      (identityMonadBaseChange F₂) e (identityMonadTwoCell e.hom).compatibility_app).inv.app X =
        (Kleisli.Adjunction.toKleisli (Monad.id D)).map (e.inv.app X.of) := rfl

-- Horizontal composition is available across a third independent category.
example {F₁ F₂ : C ⥤ D} {G₁ G₂ : D ⥤ E} (α : F₁ ⟶ F₂) (β : G₁ ⟶ G₂) :
    ((identityMonadBaseChange F₁).toEMBaseChange.comp
      (identityMonadBaseChange G₁).toEMBaseChange).lift ⟶
    ((identityMonadBaseChange F₂).toEMBaseChange.comp
      (identityMonadBaseChange G₂).toEMBaseChange).lift :=
  ((identityMonadTwoCell α).hcomp (identityMonadTwoCell β)).lift

private def identityMonadTriple {L : C ⥤ D} {M : D ⥤ C} {R : C ⥤ D}
    (t : Adjunction.Triple L M R) : EMAdjointTriple (Monad.id C) (Monad.id D) L M R where
  adjunctions := t
  leftComparison := (identityMonadBaseChange L).toEMBaseChange
  middleComparison := (identityMonadBaseChange M).toEMBaseChange
  rightComparison := (identityMonadBaseChange R).toEMBaseChange
  leftUnitCompatibility := by
    simp [identityMonadBaseChange,
      EMBaseChange.comp, EMBaseChange.id, Monad.id]
  leftCounitCompatibility := by
    simp [identityMonadBaseChange,
      EMBaseChange.comp, EMBaseChange.id, Monad.id]
  rightUnitCompatibility := by
    simp [identityMonadBaseChange,
      EMBaseChange.comp, EMBaseChange.id, Monad.id]
  rightCounitCompatibility := by
    simp [identityMonadBaseChange,
      EMBaseChange.comp, EMBaseChange.id, Monad.id]

example {L : C ⥤ D} {M : D ⥤ C} {R : C ⥤ D} (t : Adjunction.Triple L M R) :
    Adjunction.Triple (identityMonadBaseChange L).lift (identityMonadBaseChange M).lift
      (identityMonadBaseChange R).lift :=
  (identityMonadTriple t).lift

-- The lifted unit and counit recover the supplied carrier maps.
example {L : C ⥤ D} {M : D ⥤ C} {R : C ⥤ D} (t : Adjunction.Triple L M R)
    (A : (Monad.id C).Algebra) :
    ((identityMonadTriple t).lift.adj₁.unit.app A).f = t.adj₁.unit.app A.A := by
  change (𝟙 A.A ≫ t.adj₁.unit.app A.A ≫ 𝟙 (M.obj (L.obj A.A))) = t.adj₁.unit.app A.A
  exact (Category.id_comp _).trans (Category.comp_id _)

example {L : C ⥤ D} {M : D ⥤ C} {R : C ⥤ D} (t : Adjunction.Triple L M R)
    (A : (Monad.id D).Algebra) :
    ((identityMonadTriple t).lift.adj₁.counit.app A).f = t.adj₁.counit.app A.A := by
  change (𝟙 (L.obj (M.obj A.A)) ≫ t.adj₁.counit.app A.A ≫ 𝟙 A.A) = t.adj₁.counit.app A.A
  exact (Category.id_comp _).trans (Category.comp_id _)

end IndependentCategories

section UniverseChangingOption

private def optionLiftComparison :
    uliftFunctor.{w, u} ⋙ (ofTypeMonad Option).toFunctor ≅
      (ofTypeMonad Option).toFunctor ⋙ uliftFunctor.{w, u} :=
  NatIso.ofComponents
    (fun X =>
      { hom := ↾(fun x => ULift.up (x.map ULift.down))
        inv := ↾(fun x => x.down.map ULift.up)
        hom_inv_id := by
          ext x
          cases x <;> rfl
        inv_hom_id := by
          ext x
          rcases x with ⟨x⟩
          cases x <;> rfl })
    (by
      intro X Y f
      ext x
      cases x <;> rfl)

private def optionLift :
    StrongEMBaseChange (ofTypeMonad Option) (ofTypeMonad Option) uliftFunctor.{w, u} where
  comparison := optionLiftComparison.hom
  unit_app := by
    intro X
    ext x
    rfl
  multiplication_app := by
    intro X
    ext x
    cases x with
    | none => rfl
    | some x => cases x <;> rfl
  comparison_isIso := optionLiftComparison.isIso_hom

private theorem optionLift_comparisonIso :
    optionLift.{w, u}.comparisonIso = optionLiftComparison.{w, u} := by
  apply Iso.ext
  rfl

-- The left-adjoint comparison is pure identity, not the right-adjoint comparison.
example {X : Type u} (x : ULift.{w} X) :
    (optionLift.{w, u}.toKleisliIso.hom.app X).of x = some x := rfl

example {X : Type u} (x : ULift.{w} X) :
    (optionLift.{w, u}.toKleisliIso.inv.app X).of x = some x := rfl

-- Free-algebra transport crosses universes while retaining the failure case.
example (X : Type u) :
    (optionLift.{w, u}.freeIso.inv.app X).f (ULift.up (none : Option X)) = none := by
  change optionLift.{w, u}.comparisonIso.inv.app X (ULift.up (none : Option X)) = none
  rw [optionLift_comparisonIso]
  rfl

example {X : Type u} (x : X) :
    (optionLift.{w, u}.freeIso.hom.app X).f (some (ULift.up x)) = ULift.up (some x) :=
  rfl

-- Both directions of the free-algebra comparison are inverse on arbitrary inputs.
example {X : Type u} (x : Option (ULift.{w} X)) :
    (optionLift.{w, u}.freeIso.inv.app X).f
      ((optionLift.{w, u}.freeIso.hom.app X).f x) = x := by
  have h := optionLift.{w, u}.freeIso.hom_inv_id_app X
  exact congrArg (fun f => f.f x) h

private def failLift : Kleisli.mk (ofTypeMonad Option) PUnit ⟶
    Kleisli.mk (ofTypeMonad Option) Bool :=
  ⟨↾(fun _ => none)⟩

private def flipLift : Kleisli.mk (ofTypeMonad Option) Bool ⟶
    Kleisli.mk (ofTypeMonad Option) Bool :=
  ⟨↾(fun b => some (!b))⟩

example : (optionLift.{1, 0}.kleisliFunctor.map failLift).of (ULift.up PUnit.unit) = none := by
  change (uliftFunctor.{1, 0}.map failLift.of ≫
    optionLift.{1, 0}.comparisonIso.inv.app Bool) (ULift.up PUnit.unit) = none
  rw [optionLift_comparisonIso]
  rfl

example : (optionLift.{1, 0}.kleisliFunctor.map flipLift).of (ULift.up true) =
    some (ULift.up false) := by
  change (uliftFunctor.{1, 0}.map flipLift.of ≫
    optionLift.{1, 0}.comparisonIso.inv.app Bool) (ULift.up true) = some (ULift.up false)
  rw [optionLift_comparisonIso]
  rfl

-- The comparison to free algebras is natural for an effectful operation.
example :
    (optionLift.{1, 0}.kleisliFunctor ⋙ kleisliToFreeAlgebra (ofTypeMonad Option)).map flipLift ≫
        optionLift.{1, 0}.kleisliToFreeAlgebraIso.hom.app (Kleisli.mk (ofTypeMonad Option) Bool) =
      optionLift.{1, 0}.kleisliToFreeAlgebraIso.hom.app (Kleisli.mk (ofTypeMonad Option) Bool) ≫
        (kleisliToFreeAlgebra (ofTypeMonad Option) ⋙ optionLift.{1, 0}.lift).map flipLift :=
  optionLift.{1, 0}.kleisliToFreeAlgebraIso.hom.naturality flipLift

end UniverseChangingOption

end CategoryTheory.Monad
