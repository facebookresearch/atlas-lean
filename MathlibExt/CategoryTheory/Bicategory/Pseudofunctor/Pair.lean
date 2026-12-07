/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Ext

/-!
# Pairing two actual pseudofunctors with the same source

Every object, one-cell, two-cell and comparison is the original
pair of the two supplied functor components. Precomposition and
the actual strict product swap preserve these complete records.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe uA vA wA uB vB wB uC vC wC uD vD wD

open CategoryTheory
open scoped Bicategory

namespace CategoryTheory.Pseudofunctor

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {D : Type uD} [Bicategory.{wD, vD} D]

/-- Both actual functors with the same source form their complete product-valued pseudofunctor. -/
def pair (F : A ⥤ᵖ B) (G : A ⥤ᵖ C) : A ⥤ᵖ (B × C) where
  obj a := (F.obj a, G.obj a)
  map f := (F.map f, G.map f)
  map₂ η := (F.map₂ η, G.map₂ η)
  map₂_id _ := by apply Prod.ext <;> simp
  map₂_comp _ _ := by apply Prod.ext <;> simp
  mapId a := Iso.prod (F.mapId a) (G.mapId a)
  mapComp f g := Iso.prod (F.mapComp f g) (G.mapComp f g)
  map₂_whisker_left := by intros; apply Prod.ext <;> simp
  map₂_whisker_right := by intros; apply Prod.ext <;> simp
  map₂_associator := by intros; apply Prod.ext <;> simp
  map₂_left_unitor := by intros; apply Prod.ext <;> simp
  map₂_right_unitor := by intros; apply Prod.ext <;> simp

/-- Precomposition retains the same whole pair of actual source functors and all of their
comparison maps. -/
theorem comp_pair (H : D ⥤ᵖ A) (F : A ⥤ᵖ B) (G : A ⥤ᵖ C) :
    H.comp (pair F G) = pair (H.comp F) (H.comp G) := by
  refine Pseudofunctor.ext' rfl ?_ ?_
  · intro a
    apply heq_of_eq
    apply Iso.ext
    apply Prod.ext <;> rfl
  · intro a b c f g
    apply heq_of_eq
    apply Iso.ext
    apply Prod.ext <;> rfl

/-- The actual strict product swap exchanges both entire component functors, including their native
unit and composition Isos. -/
theorem pair_swap (F : A ⥤ᵖ B) (G : A ⥤ᵖ C) :
    (pair F G).comp (Bicategory.Prod.swap B C).toPseudofunctor = pair G F := by
  refine Pseudofunctor.ext' rfl ?_ ?_
  · intro a
    apply heq_of_eq
    apply Iso.ext
    apply Prod.ext
    · change (G.mapId a).hom ≫ 𝟙 (𝟙 (G.obj a)) = (G.mapId a).hom
      exact Category.comp_id _
    · change (F.mapId a).hom ≫ 𝟙 (𝟙 (F.obj a)) = (F.mapId a).hom
      exact Category.comp_id _
  · intro a b c f g
    apply heq_of_eq
    apply Iso.ext
    apply Prod.ext
    · change (G.mapComp f g).hom ≫ 𝟙 (G.map f ≫ G.map g) = (G.mapComp f g).hom
      exact Category.comp_id _
    · change (F.mapComp f g).hom ≫ 𝟙 (F.map f ≫ F.map g) = (F.mapComp f g).hom
      exact Category.comp_id _

end CategoryTheory.Pseudofunctor
