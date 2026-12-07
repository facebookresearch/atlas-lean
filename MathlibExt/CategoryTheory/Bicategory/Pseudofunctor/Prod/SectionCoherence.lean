/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod.Coherence

/-!
# Product-section coherence

Complete pseudofunctor equalities for commuting fixed product sections through
product maps and strict unassociation.  Every mapId and mapComp cap is retained.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor

open Bicategory

universe wA vA uA wB vB uB wR vR uR wC vC uC

section Split

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {R : Type uR} [Bicategory.{wR, vR} R]

private theorem sectL_comp_prodMap_toPrelax (K : A ⥤ᵖ B) (r : R) :
    ((Bicategory.Prod.sectL A r).toPseudofunctor.comp
      (K.prodMap (Pseudofunctor.id R))).toPrelaxFunctor =
    (K.comp (Bicategory.Prod.sectL B r).toPseudofunctor).toPrelaxFunctor := by
  rfl

private theorem sectL_comp_prodMap_mapId
    (K : A ⥤ᵖ B) (r : R) (a : A) :
    HEq
      (((Bicategory.Prod.sectL A r).toPseudofunctor.comp
        (K.prodMap (Pseudofunctor.id R))).mapId a)
      ((K.comp (Bicategory.Prod.sectL B r).toPseudofunctor).mapId a) := by
  apply heq_of_eq
  apply Iso.ext
  apply Prod.ext
  · change K.map₂ (𝟙 (𝟙 a)) ≫ (K.mapId a).hom =
      (K.mapId a).hom ≫ 𝟙 (𝟙 (K.obj a))
    exact Eq.trans
      (congrArg
        (fun m : K.map (𝟙 a) ⟶ K.map (𝟙 a) =>
          m ≫ (K.mapId a).hom)
        (K.map₂_id (𝟙 a)))
      (Eq.trans (Category.id_comp _) (Category.comp_id _).symm)
  · change 𝟙 (𝟙 r) ≫ 𝟙 (𝟙 r) = 𝟙 (𝟙 r) ≫ 𝟙 (𝟙 r)
    rfl

private theorem sectL_comp_prodMap_mapComp
    (K : A ⥤ᵖ B) (r : R)
    {a b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    HEq
      (((Bicategory.Prod.sectL A r).toPseudofunctor.comp
        (K.prodMap (Pseudofunctor.id R))).mapComp f g)
      ((K.comp (Bicategory.Prod.sectL B r).toPseudofunctor).mapComp f g) := by
  apply heq_of_eq
  apply Iso.ext
  apply Prod.ext
  · change K.map₂ (𝟙 (f ≫ g)) ≫ (K.mapComp f g).hom =
      (K.mapComp f g).hom ≫ 𝟙 (K.map f ≫ K.map g)
    exact Eq.trans
      (congrArg
        (fun m : K.map (f ≫ g) ⟶ K.map (f ≫ g) =>
          m ≫ (K.mapComp f g).hom)
        (K.map₂_id (f ≫ g)))
      (Eq.trans (Category.id_comp _) (Category.comp_id _).symm)
  · change (λ_ (𝟙 r)).inv ≫ 𝟙 ((𝟙 r) ≫ (𝟙 r)) =
      𝟙 (𝟙 r) ≫ (λ_ (𝟙 r)).inv
    exact Eq.trans (Category.comp_id _) (Category.id_comp _).symm

/-- A fixed right factor commutes with an arbitrary map of the left factor as
a complete pseudofunctor equality. -/
theorem sectL_comp_prodMap (K : A ⥤ᵖ B) (r : R) :
    (Bicategory.Prod.sectL A r).toPseudofunctor.comp
        (K.prodMap (Pseudofunctor.id R)) =
      K.comp (Bicategory.Prod.sectL B r).toPseudofunctor := by
  exact Pseudofunctor.ext'
    (sectL_comp_prodMap_toPrelax K r)
    (sectL_comp_prodMap_mapId K r)
    (sectL_comp_prodMap_mapComp K r)

private theorem sectR_comp_unassoc_toPrelax
    {C : Type uR} [Bicategory.{wR, vR} C] (a : A) :
    ((Bicategory.Prod.sectR a (B × C)).toPseudofunctor.comp
      (Pseudofunctor.unassoc A B C)).toPrelaxFunctor =
    ((Bicategory.Prod.sectR a B).toPseudofunctor.prodMap
      (Pseudofunctor.id C)).toPrelaxFunctor := by
  rfl

private theorem sectR_comp_unassoc_mapId
    {C : Type uR} [Bicategory.{wR, vR} C] (a : A) (p : B × C) :
    HEq
      (((Bicategory.Prod.sectR a (B × C)).toPseudofunctor.comp
        (Pseudofunctor.unassoc A B C)).mapId p)
      (((Bicategory.Prod.sectR a B).toPseudofunctor.prodMap
        (Pseudofunctor.id C)).mapId p) := by
  apply heq_of_eq
  apply Iso.ext
  apply Prod.ext
  · apply Prod.ext
    · exact Category.id_comp _
    · exact Category.id_comp _
  · exact Category.id_comp _

private theorem sectR_comp_unassoc_mapComp
    {C : Type uR} [Bicategory.{wR, vR} C] (a : A)
    {p q r : B × C} (f : p ⟶ q) (g : q ⟶ r) :
    HEq
      (((Bicategory.Prod.sectR a (B × C)).toPseudofunctor.comp
        (Pseudofunctor.unassoc A B C)).mapComp f g)
      (((Bicategory.Prod.sectR a B).toPseudofunctor.prodMap
        (Pseudofunctor.id C)).mapComp f g) := by
  apply heq_of_eq
  apply Iso.ext
  apply Prod.ext
  · apply Prod.ext
    · exact Category.comp_id _
    · exact Category.comp_id _
  · exact Category.comp_id _

/-- A fixed left section followed by strict unassociation is the product of
the smaller fixed section with the identity pseudofunctor. -/
theorem sectR_comp_unassoc
    {C : Type uR} [Bicategory.{wR, vR} C] (a : A) :
    (Bicategory.Prod.sectR a (B × C)).toPseudofunctor.comp
        (Pseudofunctor.unassoc A B C) =
      (Bicategory.Prod.sectR a B).toPseudofunctor.prodMap
        (Pseudofunctor.id C) := by
  exact Pseudofunctor.ext'
    (sectR_comp_unassoc_toPrelax a)
    (sectR_comp_unassoc_mapId a)
    (sectR_comp_unassoc_mapComp a)

end Split

section Remaining

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {C : Type uC} [Bicategory.{wC, vC} C]

/-- A fixed left section commutes with an arbitrary map of the right factor as
a complete pseudofunctor equality. -/
theorem sectR_comp_prodMap (s : A) (K : B ⥤ᵖ C) :
    (Bicategory.Prod.sectR s B).toPseudofunctor.comp
        ((Pseudofunctor.id A).prodMap K) =
      K.comp (Bicategory.Prod.sectR s C).toPseudofunctor := by
  let S : B ⥤ᵖ (A × B) :=
    (Bicategory.Prod.sectR s B).toPseudofunctor
  let targetSection : C ⥤ᵖ (A × C) :=
    (Bicategory.Prod.sectR s C).toPseudofunctor
  let V : (A × B) ⥤ᵖ (A × C) :=
    (Pseudofunctor.id A).prodMap K
  change S.comp V = K.comp targetSection
  refine Pseudofunctor.ext' rfl
    (fun b => heq_of_eq (Iso.ext ?_))
    (fun η θ => heq_of_eq (Iso.ext ?_))
  · apply Prod.ext
    · change 𝟙 (𝟙 s) ≫ 𝟙 (𝟙 s) = 𝟙 (𝟙 s) ≫ 𝟙 (𝟙 s)
      rfl
    · change K.map₂ (𝟙 (𝟙 b)) ≫ (K.mapId b).hom =
        (K.mapId b).hom ≫ 𝟙 (𝟙 (K.obj b))
      exact Eq.trans
        (congrArg
          (fun m : K.map (𝟙 b) ⟶ K.map (𝟙 b) =>
            m ≫ (K.mapId b).hom)
          (K.map₂_id (𝟙 b)))
        (Eq.trans (Category.id_comp _) (Category.comp_id _).symm)
  · apply Prod.ext
    · change (ρ_ (𝟙 s)).inv ≫ 𝟙 ((𝟙 s) ≫ (𝟙 s)) =
        𝟙 (𝟙 s) ≫ (ρ_ (𝟙 s)).inv
      exact Eq.trans (Category.comp_id _) (Category.id_comp _).symm
    · change K.map₂ (𝟙 (η ≫ θ)) ≫ (K.mapComp η θ).hom =
        (K.mapComp η θ).hom ≫ 𝟙 (K.map η ≫ K.map θ)
      exact Eq.trans
        (congrArg
          (fun m : K.map (η ≫ θ) ⟶ K.map (η ≫ θ) =>
            m ≫ (K.mapComp η θ).hom)
          (K.map₂_id (η ≫ θ)))
        (Eq.trans (Category.id_comp _) (Category.comp_id _).symm)

/-- Fixing the middle factor and then strictly unassociating a product is the
product of the smaller fixed section with the identity pseudofunctor. -/
theorem middleSection_comp_unassoc (q : B) :
    ((Pseudofunctor.id A).prodMap
        (Bicategory.Prod.sectR q C).toPseudofunctor).comp
        (Pseudofunctor.unassoc A B C) =
      (Bicategory.Prod.sectL A q).toPseudofunctor.prodMap
        (Pseudofunctor.id C) := by
  let S : (A × C) ⥤ᵖ (A × (B × C)) :=
    (Pseudofunctor.id A).prodMap
      (Bicategory.Prod.sectR q C).toPseudofunctor
  let U : (A × (B × C)) ⥤ᵖ ((A × B) × C) :=
    Pseudofunctor.unassoc A B C
  let targetSection : (A × C) ⥤ᵖ ((A × B) × C) :=
    (Bicategory.Prod.sectL A q).toPseudofunctor.prodMap
      (Pseudofunctor.id C)
  change S.comp U = targetSection
  refine Pseudofunctor.ext' rfl
    (fun p => heq_of_eq (Iso.ext ?_))
    (fun f g => heq_of_eq (Iso.ext ?_))
  · apply Prod.ext
    · apply Prod.ext
      · exact Category.id_comp _
      · exact Category.id_comp _
    · exact Category.id_comp _
  · apply Prod.ext
    · apply Prod.ext
      · exact Category.comp_id _
      · change (ρ_ (𝟙 q)).inv ≫ 𝟙 _ = (λ_ (𝟙 q)).inv
        exact (Category.comp_id _).trans
          (@Bicategory.unitors_inv_equal B _ q).symm
    · exact Category.comp_id _

/-- Fixing the last factor and then strictly unassociating a product is the
fixed section of the reassociated product. -/
theorem lastSection_comp_unassoc (r : C) :
    ((Pseudofunctor.id A).prodMap
        (Bicategory.Prod.sectL B r).toPseudofunctor).comp
        (Pseudofunctor.unassoc A B C) =
      (Bicategory.Prod.sectL (A × B) r).toPseudofunctor := by
  let S : (A × B) ⥤ᵖ (A × (B × C)) :=
    (Pseudofunctor.id A).prodMap
      (Bicategory.Prod.sectL B r).toPseudofunctor
  let U : (A × (B × C)) ⥤ᵖ ((A × B) × C) :=
    Pseudofunctor.unassoc A B C
  let targetSection : (A × B) ⥤ᵖ ((A × B) × C) :=
    (Bicategory.Prod.sectL (A × B) r).toPseudofunctor
  change S.comp U = targetSection
  refine Pseudofunctor.ext' rfl
    (fun p => heq_of_eq (Iso.ext ?_))
    (fun f g => heq_of_eq (Iso.ext ?_))
  · apply Prod.ext
    · apply Prod.ext
      · exact Category.id_comp _
      · exact Category.id_comp _
    · exact Category.id_comp _
  · apply Prod.ext
    · apply Prod.ext
      · exact Category.comp_id _
      · exact Category.comp_id _
    · exact Category.comp_id _

end Remaining

end CategoryTheory.Pseudofunctor
