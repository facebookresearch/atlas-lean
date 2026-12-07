/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Pair

/-!
# The actual strict associativity of product domains and whole functor pairing

The strict reassociation preserves every original component.
Both domain inverse equations and the paired-functor equation
retain all units, compositors and arbitrary two-cell maps.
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

/-- The actual strict product reassociation keeps the same three native factors. -/
def assoc (A : Type uA) [Bicategory.{wA, vA} A] (B : Type uB) [Bicategory.{wB, vB} B]
    (C : Type uC) [Bicategory.{wC, vC} C] : ((A × B) × C) ⥤ᵖ (A × (B × C)) where
  obj a := (a.1.1, a.1.2, a.2)
  map f := (f.1.1, f.1.2, f.2)
  map₂ η := (η.1.1, η.1.2, η.2)
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left := by intros; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  map₂_whisker_right := by intros; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  map₂_associator := by intros; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  map₂_left_unitor := by intros; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  map₂_right_unitor := by intros; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp

/-- Both complete strict reassociation maps recover the same left product domain. -/
theorem assoc_unassoc : (assoc A B C).comp (unassoc A B C) = Pseudofunctor.id ((A × B) × C) := by
  refine Pseudofunctor.ext' rfl ?_ ?_
  · intro a
    apply heq_of_eq
    apply Iso.ext
    change 𝟙 (𝟙 a) ≫ 𝟙 (𝟙 a) = 𝟙 (𝟙 a)
    exact Category.id_comp _
  · intro a b c f g
    apply heq_of_eq
    apply Iso.ext
    change 𝟙 (f ≫ g) ≫ 𝟙 (f ≫ g) = 𝟙 (f ≫ g)
    exact Category.id_comp _

/-- Both complete strict reassociation maps recover the same right product domain. -/
theorem unassoc_assoc : (unassoc A B C).comp (assoc A B C) = Pseudofunctor.id (A × (B × C)) := by
  refine Pseudofunctor.ext' rfl ?_ ?_
  · intro a
    apply heq_of_eq
    apply Iso.ext
    change 𝟙 (𝟙 a) ≫ 𝟙 (𝟙 a) = 𝟙 (𝟙 a)
    exact Category.id_comp _
  · intro a b c f g
    apply heq_of_eq
    apply Iso.ext
    change 𝟙 (f ≫ g) ≫ 𝟙 (f ≫ g) = 𝟙 (f ≫ g)
    exact Category.id_comp _

/-- The same complete three functors keep their whole records under the strict
product reassociation. -/
theorem pair_assoc (F : A ⥤ᵖ B) (G : A ⥤ᵖ C) (H : A ⥤ᵖ D) :
    (pair (pair F G) H).comp (assoc B C D) = pair F (pair G H) := by
  refine Pseudofunctor.ext' rfl ?_ ?_
  · intro a
    apply heq_of_eq
    apply Iso.ext
    apply Prod.ext
    · change (F.mapId a).hom ≫ 𝟙 (𝟙 (F.obj a)) = (F.mapId a).hom
      exact Category.comp_id _
    · apply Prod.ext
      · change (G.mapId a).hom ≫ 𝟙 (𝟙 (G.obj a)) = (G.mapId a).hom
        exact Category.comp_id _
      · change (H.mapId a).hom ≫ 𝟙 (𝟙 (H.obj a)) = (H.mapId a).hom
        exact Category.comp_id _
  · intro a b c f g
    apply heq_of_eq
    apply Iso.ext
    apply Prod.ext
    · change (F.mapComp f g).hom ≫ 𝟙 (F.map f ≫ F.map g) = (F.mapComp f g).hom
      exact Category.comp_id _
    · apply Prod.ext
      · change (G.mapComp f g).hom ≫ 𝟙 (G.map f ≫ G.map g) = (G.mapComp f g).hom
        exact Category.comp_id _
      · change (H.mapComp f g).hom ≫ 𝟙 (H.map f ≫ H.map g) = (H.mapComp f g).hom
        exact Category.comp_id _

end CategoryTheory.Pseudofunctor
