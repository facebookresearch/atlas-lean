/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Ext

/-!
# Product pseudofunctor coherence combinators

This module isolates the generic neutral pseudofunctor combinators for
`prodMap`, `swap`, `sectL`, `sectR`, `unassoc`, and `rev₃`.  None of these
mentions a tricategory; they are the algebra of the product bicategory
pseudofunctors that the tricategory duality transports are made of.

The identities are equalities of complete pseudofunctor values, including
unit and composition comparison isomorphisms. The product-composition and
product-reassociation identities allow independent bicategory universes.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory

open scoped Pseudofunctor.StrongTrans

universe wG vG uG wU vU uU
universe u₁ w₁ v₁ u₂ w₂ v₂ u₃ w₃ v₃ u₄ w₄ v₄ u₅ w₅ v₅ u₆ w₆ v₆

namespace Pseudofunctor

section ProdMapComp

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {A' : Type u₂} [Bicategory.{w₂, v₂} A']
  {A'' : Type u₃} [Bicategory.{w₃, v₃} A'']
  {D : Type u₄} [Bicategory.{w₄, v₄} D] {D' : Type u₅} [Bicategory.{w₅, v₅} D']
  {E : Type u₆} [Bicategory.{w₆, v₆} E]

/-- `prodMap` is functorial: `(F × G) ⋙ (F' × G') = (F ⋙ F') × (G ⋙ G')`. -/
theorem prodMap_comp (F : A ⥤ᵖ A') (F' : A' ⥤ᵖ A'') (G : D ⥤ᵖ D') (G' : D' ⥤ᵖ E) :
    (prodMap F G).comp (prodMap F' G') = prodMap (F.comp F') (G.comp G') := by
  refine ext' rfl (fun _ => heq_of_eq (Iso.ext ?_)) (fun _ _ => heq_of_eq (Iso.ext ?_)) <;>
    · refine Prod.ext ?_ ?_ <;> rfl

end ProdMapComp

section General

variable {A : Type uG} [Bicategory.{wG, vG} A] {A' : Type uG} [Bicategory.{wG, vG} A']
  {A'' : Type uG} [Bicategory.{wG, vG} A''] {D : Type uG} [Bicategory.{wG, vG} D]
  {D' : Type uG} [Bicategory.{wG, vG} D'] {E : Type uG} [Bicategory.{wG, vG} E]

/-- `prodMap_comp` with second factor identity. -/
theorem prodMap_id_comp (F : A ⥤ᵖ A') (F' : A' ⥤ᵖ A'') (D : Type uG) [Bicategory.{wG, vG} D] :
    prodMap (F.comp F') (Pseudofunctor.id D)
      = (prodMap F (Pseudofunctor.id D)).comp (prodMap F' (Pseudofunctor.id D)) := by
  rw [prodMap_comp, Pseudofunctor.id_comp']

/-- Mirror of `prodMap_id_comp`. -/
theorem prodMap_comp_id (D : Type uG) [Bicategory.{wG, vG} D] (F : A ⥤ᵖ A') (F' : A' ⥤ᵖ A'') :
    prodMap (Pseudofunctor.id D) (F.comp F')
      = (prodMap (Pseudofunctor.id D) F).comp (prodMap (Pseudofunctor.id D) F') := by
  rw [prodMap_comp, Pseudofunctor.id_comp']

/-- Naturality of `swap`: `(F × G) ⋙ swap = swap ⋙ (G × F)`. -/
theorem prodMap_comp_swap (F : A ⥤ᵖ A') (G : D ⥤ᵖ D') :
    (prodMap F G).comp (Bicategory.Prod.swap A' D').toPseudofunctor
      = (Bicategory.Prod.swap A D).toPseudofunctor.comp
          (prodMap G F) := by
  refine ext' rfl (fun _ => heq_of_eq (Iso.ext ?_)) (fun _ _ => heq_of_eq (Iso.ext ?_)) <;>
  · refine Prod.ext ?_ ?_ <;>
    · simp only [Prod.id_eq, CategoryTheory.prod_Hom, comp_mapId, prodMap_obj, prodMap_map,
        prodMap_mapId, prod_comp, CategoryTheory.prod_Hom, comp_mapComp, prodMap_obj,
        prodMap_map, prodMap_mapComp]
      first
        | exact (Category.comp_id _).trans
            (((congrArg (· ≫ _) (G.map₂_id _)).trans (Category.id_comp _)).symm)
        | exact (Category.comp_id _).trans
            (((congrArg (· ≫ _) (F.map₂_id _)).trans (Category.id_comp _)).symm)

/-- `prodMap_comp_swap` in right-associated form. -/
theorem prodMap_comp_swap_assoc (F : A ⥤ᵖ A') (G : D ⥤ᵖ D') (L : (D' × A') ⥤ᵖ E) :
    (prodMap F G).comp
        ((Bicategory.Prod.swap A' D').toPseudofunctor.comp L)
      = (Bicategory.Prod.swap A D).toPseudofunctor.comp
          ((prodMap G F).comp L) := by
  conv_lhs => rw [← Pseudofunctor.comp_assoc, prodMap_comp_swap, Pseudofunctor.comp_assoc]

/-- `sectR x ⋙ swap = sectL x`. -/
theorem sectR_comp_swap (x : A) :
    (Bicategory.Prod.sectR x D).toPseudofunctor.comp
        (Bicategory.Prod.swap A D).toPseudofunctor
      = (Bicategory.Prod.sectL D x).toPseudofunctor := by
  refine ext' rfl ?_ ?_
  · intro a
    apply heq_of_eq
    apply Iso.ext
    refine Prod.ext ?_ ?_
    · simp only [Prod.id_eq, CategoryTheory.prod_Hom, comp_mapId, Prod.sectL_mapId_hom]
      exact Category.comp_id _
    · simp only [Prod.id_eq, CategoryTheory.prod_Hom, comp_mapId, Prod.sectL_mapId_hom]
      exact Category.comp_id _
  · intro a b c f g
    apply heq_of_eq
    apply Iso.ext
    refine Prod.ext ?_ ?_
    · simp only [prod_comp, CategoryTheory.prod_Hom, comp_mapComp, Prod.sectL_mapComp_hom]
      exact Category.comp_id _
    · simp only [prod_comp, CategoryTheory.prod_Hom, comp_mapComp, Prod.sectL_mapComp_hom]
      exact Category.comp_id _

/-- Mirror of `sectR_comp_swap`. -/
theorem sectL_comp_swap (y : D) :
    (Bicategory.Prod.sectL A y).toPseudofunctor.comp
        (Bicategory.Prod.swap A D).toPseudofunctor
      = (Bicategory.Prod.sectR y A).toPseudofunctor := by
  have h_swap : (Bicategory.Prod.swap D A).toPseudofunctor.comp
      (Bicategory.Prod.swap A D).toPseudofunctor = Pseudofunctor.id _ := by
    refine ext' rfl ?_ ?_
    · intro a
      apply heq_of_eq
      apply Iso.ext
      refine Prod.ext ?_ ?_
      · simp only [Prod.id_eq, CategoryTheory.prod_Hom, comp_mapId, id_mapId]
        exact Category.comp_id _
      · simp only [Prod.id_eq, CategoryTheory.prod_Hom, comp_mapId, id_mapId]
        exact Category.comp_id _
    · intro a b c f g
      apply heq_of_eq
      apply Iso.ext
      refine Prod.ext ?_ ?_
      · simp only [prod_comp, CategoryTheory.prod_Hom, comp_mapComp, id_mapComp]
        exact Category.comp_id _
      · simp only [prod_comp, CategoryTheory.prod_Hom, comp_mapComp, id_mapComp]
        exact Category.comp_id _
  have hR := sectR_comp_swap (A:=D) (D:=A) y
  calc
    (Bicategory.Prod.sectL A y).toPseudofunctor.comp (Bicategory.Prod.swap A D).toPseudofunctor
        = ((Bicategory.Prod.sectR y A).toPseudofunctor.comp
          (Bicategory.Prod.swap D A).toPseudofunctor).comp
          (Bicategory.Prod.swap A D).toPseudofunctor := by rw [hR]
    _ = (Bicategory.Prod.sectR y A).toPseudofunctor.comp
          ((Bicategory.Prod.swap D A).toPseudofunctor.comp
            (Bicategory.Prod.swap A D).toPseudofunctor) := by rw [Pseudofunctor.comp_assoc]
    _ = (Bicategory.Prod.sectR y A).toPseudofunctor.comp (Pseudofunctor.id _) := by rw [h_swap]
    _ = (Bicategory.Prod.sectR y A).toPseudofunctor := by rw [Pseudofunctor.comp_id']

end General

section Uniform

variable {P : Type uU} [Bicategory.{wU, vU} P] {Q : Type uU} [Bicategory.{wU, vU} Q]
  {R : Type uU} [Bicategory.{wU, vU} R] {T : Type uU} [Bicategory.{wU, vU} T]

/-- `unassoc ⋙ (swap × 1) ⋙ swap = rev₃`. -/
theorem unassoc_swap :
    (unassoc P Q R).comp
      ((prodMap (Bicategory.Prod.swap P Q).toPseudofunctor
          (Pseudofunctor.id R)).comp
        (Bicategory.Prod.swap (Q × P) R).toPseudofunctor)
      = (Bicategory.Prod.rev₃ P Q R).toPseudofunctor := by
  refine ext' rfl (fun _ => heq_of_eq (Iso.ext ?_)) (fun _ _ => heq_of_eq (Iso.ext ?_)) <;>
  · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    · exact (Category.id_comp _).trans (Category.id_comp _)

/-- `unassoc_swap` in right-associated form. -/
theorem unassoc_swap_assoc (L : (R × Q × P) ⥤ᵖ T) :
    (unassoc P Q R).comp
      ((prodMap (Bicategory.Prod.swap P Q).toPseudofunctor
          (Pseudofunctor.id R)).comp
        ((Bicategory.Prod.swap (Q × P) R).toPseudofunctor.comp L))
      = (Bicategory.Prod.rev₃ P Q R).toPseudofunctor.comp L := by
  conv_lhs =>
    rw [← Pseudofunctor.comp_assoc (prodMap (Bicategory.Prod.swap P Q).toPseudofunctor
            (Pseudofunctor.id R))
          (Bicategory.Prod.swap (Q × P) R).toPseudofunctor L,
        ← Pseudofunctor.comp_assoc (unassoc P Q R) _ L, unassoc_swap]

/-- `(1 × swap) ⋙ swap = rev₃ ⋙ unassoc`. -/
theorem prodMap_swap_swap :
    (prodMap (Pseudofunctor.id P)
        (Bicategory.Prod.swap Q R).toPseudofunctor).comp
      (Bicategory.Prod.swap P (R × Q)).toPseudofunctor
      = (Bicategory.Prod.rev₃ P Q R).toPseudofunctor.comp
          (unassoc R Q P) := by
  refine ext' rfl (fun _ => heq_of_eq (Iso.ext ?_)) (fun _ _ => heq_of_eq (Iso.ext ?_)) <;>
  · refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
    rfl

/-- `prodMap_swap_swap` in right-associated form. -/
theorem prodMap_swap_swap_assoc (L : ((R × Q) × P) ⥤ᵖ T) :
    (prodMap (Pseudofunctor.id P)
        (Bicategory.Prod.swap Q R).toPseudofunctor).comp
      ((Bicategory.Prod.swap P (R × Q)).toPseudofunctor.comp L)
      = (Bicategory.Prod.rev₃ P Q R).toPseudofunctor.comp
          ((unassoc R Q P).comp L) := by
  conv_lhs => rw [← Pseudofunctor.comp_assoc, prodMap_swap_swap, Pseudofunctor.comp_assoc]

end Uniform

namespace ProductAssociationRecords

universe uX vX wX uA vA wA uB vB wB uC vC wC uD vD wD uY vY wY uE vE wE

variable {P : Type uX} [Bicategory.{wX, vX} P]
  {Q : Type uA} [Bicategory.{wA, vA} Q] {R : Type uB} [Bicategory.{wB, vB} R]
  {P' : Type uC} [Bicategory.{wC, vC} P'] {Q' : Type uD} [Bicategory.{wD, vD} Q']
  {R' : Type uY} [Bicategory.{wY, vY} R']

/-- Product reassociation retains the complete maps, identities and compositors of all three arbitrary pseudofunctors.
-/
theorem unassoc_prodMap (F : P ⥤ᵖ P') (G : Q ⥤ᵖ Q') (H : R ⥤ᵖ R') :
    (prodMap F (prodMap G H)).comp (unassoc P' Q' R') =
      (unassoc P Q R).comp (prodMap (prodMap F G) H) := by

  refine ext' rfl ?_ ?_
  · intro x
    apply heq_of_eq
    apply Iso.ext
    dsimp only [prodMap, unassoc, Pseudofunctor.comp, PrelaxFunctor.comp,
      PrelaxFunctorStruct.comp, Prefunctor.comp, PrelaxFunctor.map₂Iso,
      PrelaxFunctor.mapFunctor, Functor.mapIso, Iso.trans, Iso.refl, Iso.prod]
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · change (F.mapId x.1).hom ≫ 𝟙 _ =
        F.map₂ (𝟙 (𝟙 x.1)) ≫ (F.mapId x.1).hom
      rw [F.map₂_id]
      simp only [Category.id_comp, Category.comp_id]
    · change (G.mapId x.2.1).hom ≫ 𝟙 _ =
        G.map₂ (𝟙 (𝟙 x.2.1)) ≫ (G.mapId x.2.1).hom
      rw [G.map₂_id]
      simp only [Category.id_comp, Category.comp_id]
    · change (H.mapId x.2.2).hom ≫ 𝟙 _ =
        H.map₂ (𝟙 (𝟙 x.2.2)) ≫ (H.mapId x.2.2).hom
      rw [H.map₂_id]
      simp only [Category.id_comp, Category.comp_id]
  · intro a b c f g
    apply heq_of_eq
    apply Iso.ext
    dsimp only [prodMap, unassoc, Pseudofunctor.comp, PrelaxFunctor.comp,
      PrelaxFunctorStruct.comp, Prefunctor.comp, PrelaxFunctor.map₂Iso,
      PrelaxFunctor.mapFunctor, Functor.mapIso, Iso.trans, Iso.refl, Iso.prod]
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · change (F.mapComp f.1 g.1).hom ≫ 𝟙 _ =
        F.map₂ (𝟙 (f.1 ≫ g.1)) ≫ (F.mapComp f.1 g.1).hom
      rw [F.map₂_id]
      simp only [Category.id_comp, Category.comp_id]
    · change (G.mapComp f.2.1 g.2.1).hom ≫ 𝟙 _ =
        G.map₂ (𝟙 (f.2.1 ≫ g.2.1)) ≫ (G.mapComp f.2.1 g.2.1).hom
      rw [G.map₂_id]
      simp only [Category.id_comp, Category.comp_id]
    · change (H.mapComp f.2.2 g.2.2).hom ≫ 𝟙 _ =
        H.map₂ (𝟙 (f.2.2 ≫ g.2.2)) ≫ (H.mapComp f.2.2 g.2.2).hom
      rw [H.map₂_id]
      simp only [Category.id_comp, Category.comp_id]

/-- The same full arbitrary product-association square retains any complete following pseudofunctor. -/
theorem unassoc_prodMap_assoc {S : Type uE} [Bicategory.{wE, vE} S]
    (F : P ⥤ᵖ P') (G : Q ⥤ᵖ Q') (H : R ⥤ᵖ R') (L : ((P' × Q') × R') ⥤ᵖ S) :
    (unassoc P Q R).comp ((prodMap (prodMap F G) H).comp L) =
      (prodMap F (prodMap G H)).comp ((unassoc P' Q' R').comp L) := by
  rw [← comp_assoc, ← unassoc_prodMap, comp_assoc]


end ProductAssociationRecords


end Pseudofunctor

end CategoryTheory
