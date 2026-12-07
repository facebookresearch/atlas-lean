/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Yoneda.UliftRestriction

/-!
Checks for canonical map computation, inverse transport, naturality, and composition while
keeping both hom universes and the value universe independent.
-/

open CategoryTheory Opposite

universe w t v₁ v₂ v₃ u₁ u₂ u₃

namespace UliftRestrictionTests

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {E : Type u₃} [Category.{v₃} E]
variable (F : C ⥤ D) (G : D ⥤ E)

example {X Y : C} (f : Y ⟶ X) :
    ((F.uliftYonedaComparison.{w}).app X).app (op Y) (ULift.up f) =
      ULift.up (F.map f) := rfl

example {X Y : C} (f : X ⟶ Y) :
    (CategoryTheory.uliftYoneda.{max v₂ w}).map f ≫
        (F.uliftYonedaComparison.{w}).app Y =
      (F.uliftYonedaComparison.{w}).app X ≫
        (F ⋙ CategoryTheory.uliftYoneda.{max v₁ w} ⋙
          (Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (Type max v₁ v₂ w)).obj F.op).map f :=
  (F.uliftYonedaComparison.{w}).naturality f

example (X : C) :
    CategoryTheory.uliftYonedaMap.{max v₁ v₂ v₃ w} (F ⋙ G) X =
      CategoryTheory.uliftYonedaMap.{max v₁ v₂ v₃ w} F X ≫
        Functor.whiskerLeft F.op
          (CategoryTheory.uliftYonedaMap.{max v₁ v₂ v₃ w} G (F.obj X)) :=
  uliftYonedaMap_comp F G X

example (X : C) :
    CategoryTheory.uliftYonedaMap.{w} (𝟭 C) X = 𝟙 _ :=
  uliftYonedaMap_id X

variable (hF : F.FullyFaithful)

example (X : C) : IsIso (CategoryTheory.uliftYonedaMap.{w} F X) :=
  hF.isIso_uliftYonedaMap X

example : IsIso (F.uliftYonedaComparison.{w}) := hF.isIso_uliftYonedaComparison

example (X : C) : (F.uliftYonedaComparison.{w}).app X =
    CategoryTheory.uliftYonedaMap.{w} F X := F.uliftYonedaComparison_app X

example : (hF.compUliftYonedaRestrictionIso.{w}).inv = F.uliftYonedaComparison.{w} :=
  hF.compUliftYonedaRestrictionIso_inv

-- With no extra universe, the comparison is Mathlib's fully faithful Yoneda isomorphism.
example : hF.compUliftYonedaRestrictionIso.{0} = hF.compUliftYonedaCompWhiskeringLeft := by
  apply Iso.ext
  rw [← Iso.inv_eq_inv]
  ext X Y f
  rfl

-- Parameter families may be empty or live in an independent universe.
example {I : Type t} (X : I → C) (Y : I → C) (f : ∀ i, Y i ⟶ X i) (i : I) :
    (((hF.compUliftYonedaRestrictionIso.{w}).inv.app (X i)).app (op (Y i)))
        (ULift.up (f i)) = ULift.up (F.map (f i)) := rfl

-- An actual inverse returns the original source arrow, rather than only an abstract isomorphism.
example {X Y : C} (f : Y ⟶ X) :
    (((hF.compUliftYonedaRestrictionIso.{w}).hom.app X).app (op Y))
        (ULift.up (F.map f)) = ULift.up f := by
  rw [hF.compUliftYonedaRestrictionIso_hom_app_app.{w} X (op Y) (F.map f)]
  simp

example {X : C} {Y : Cᵒᵖ}
    (f : (CategoryTheory.uliftYoneda.{max v₁ w}.obj (F.obj X)).obj (F.op.obj Y)) :
    (((hF.compUliftYonedaRestrictionIso.{w}).inv.app X).app Y)
        ((((hF.compUliftYonedaRestrictionIso.{w}).hom.app X).app Y) f) = f := by
  have h := congrArg (fun a ↦ (a.app Y) f)
    ((hF.compUliftYonedaRestrictionIso.{w}).hom_inv_id_app X)
  exact h

-- The inverse agrees with the prescribed fully faithful preimage on every target arrow.
example {X Y : C} (g : F.obj Y ⟶ F.obj X) :
    (((hF.compUliftYonedaRestrictionIso.{w}).hom.app X).app (op Y))
        (ULift.up g) = ULift.up (hF.preimage g) :=
  hF.compUliftYonedaRestrictionIso_hom_app_app.{w} X (op Y) g

-- The formula also computes throughout an independently universe-polymorphic family.
example {I : Type t} (X Y : I → C) (g : ∀ i, F.obj (Y i) ⟶ F.obj (X i)) (i : I) :
    (((hF.compUliftYonedaRestrictionIso.{w}).hom.app (X i)).app (op (Y i)))
        (ULift.up (g i)) = ULift.up (hF.preimage (g i)) := by
  simp only [hF.compUliftYonedaRestrictionIso_hom_app_app.{w} (X i) (op (Y i)) (g i)]

end UliftRestrictionTests
