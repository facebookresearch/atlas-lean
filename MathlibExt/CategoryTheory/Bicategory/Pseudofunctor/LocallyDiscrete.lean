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

public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import Mathlib.CategoryTheory.Bicategory.Product
public import Mathlib.CategoryTheory.Discrete.SumsProducts
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Ext
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Whiskering
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod

/-!
# Functoriality of locally discrete bicategories

Mathlib promotes an ordinary functor `F : C ⥤ D` to a pseudofunctor
`LocallyDiscrete C ⥤ᵖ LocallyDiscrete D`. This file supplies the compatible product and
higher-morphism API needed to use that construction in dimension three:

* products of locally discrete bicategories are locally discrete;
* a bifunctor `C × D ⥤ E` lifts from the product of the two locally discrete bicategories;
* ordinary natural transformations lift to strong transformations;
* ordinary natural isomorphisms lift to bicategorical equivalences.

All comparison 2-cells are equality-induced. No new locally discrete carrier is introduced.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

universe w₁ w₂ v₁ v₂ u₁ u₂
universe vC vD vE uC uD uE
universe vH uH

namespace Bicategory

/-- A product of locally discrete bicategories is locally discrete. -/
instance isLocallyDiscreteProd
    (B : Type u₁) [Bicategory.{w₁, v₁} B] [IsLocallyDiscrete B]
    (C : Type u₂) [Bicategory.{w₂, v₂} C] [IsLocallyDiscrete C] :
    IsLocallyDiscrete (B × C) := by
  intro X Y
  let : IsDiscrete (X.1 ⟶ Y.1) := inferInstance
  let : IsDiscrete (X.2 ⟶ Y.2) := inferInstance
  exact IsDiscrete.prod (X.1 ⟶ Y.1) (X.2 ⟶ Y.2)

end Bicategory

namespace Pseudofunctor

/-- A pseudofunctor into a locally discrete bicategory is determined by its underlying prelax
functor. Once the object, 1-morphism, and 2-morphism actions agree, its identity and composition
constraints are unique. -/
theorem eq_of_toPrelaxFunctor_eq_of_isLocallyDiscrete
    {A : Type u₁} [Bicategory.{w₁, v₁} A]
    {K : Type u₂} [Bicategory.{w₂, v₂} K] [Bicategory.IsLocallyDiscrete K]
    {P Q : A ⥤ᵖ K} (h : P.toPrelaxFunctor = Q.toPrelaxFunctor) : P = Q := by
  cases P
  cases Q
  cases h
  refine Pseudofunctor.ext' rfl (fun _ => ?_) (fun _ _ => ?_)
  · exact heq_of_eq (Iso.ext (Subsingleton.elim _ _))
  · exact heq_of_eq (Iso.ext (Subsingleton.elim _ _))

end Pseudofunctor

namespace Functor

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {E : Type uE} [Category.{vE} E]

/-- Lift an ordinary bifunctor to a pseudofunctor from the product of locally discrete
bicategories.

This is the product-domain companion to Mathlib's `Functor.toPseudofunctor`. -/
def toLocallyDiscretePseudofunctor₂ (F : C × D ⥤ E) :
    LocallyDiscrete C × LocallyDiscrete D ⥤ᵖ LocallyDiscrete E :=
  pseudofunctorOfIsLocallyDiscrete
    (fun X => .mk (F.obj (X.1.as, X.2.as)))
    (fun f => (F.map (f.1.as ×ₘ f.2.as)).toLoc)
    (fun X => eqToIso (by
      apply Discrete.ext
      simpa using F.map_id (X.1.as, X.2.as)))
    (fun f g => eqToIso (by
      apply Discrete.ext
      simpa using F.map_comp (f.1.as ×ₘ f.2.as) (g.1.as ×ₘ g.2.as)))

@[simp]
theorem toLocallyDiscretePseudofunctor₂_obj (F : C × D ⥤ E)
    (X : LocallyDiscrete C × LocallyDiscrete D) :
    F.toLocallyDiscretePseudofunctor₂.obj X = .mk (F.obj (X.1.as, X.2.as)) :=
  rfl

@[simp]
theorem toLocallyDiscretePseudofunctor₂_map (F : C × D ⥤ E)
    {X Y : LocallyDiscrete C × LocallyDiscrete D} (f : X ⟶ Y) :
    F.toLocallyDiscretePseudofunctor₂.map f =
      (F.map (f.1.as ×ₘ f.2.as)).toLoc :=
  rfl

/-! ## Compatibility with identity, composition, and products -/

/-- The locally discrete lift preserves identity functors as an equality of pseudofunctors. -/
theorem toPseudofunctor_id (C : Type uC) [Category.{vC} C] :
    (𝟭 C).toPseudofunctor = Pseudofunctor.id (LocallyDiscrete C) := by
  apply Pseudofunctor.eq_of_toPrelaxFunctor_eq_of_isLocallyDiscrete
  apply PrelaxFunctor.ext'
  · rfl
  · intro X Y f
    exact HEq.rfl
  · intro X Y f g η
    exact heq_of_eq (Subsingleton.elim _ _)

/-- The locally discrete lift preserves composition of ordinary functors. -/
theorem toPseudofunctor_comp
    {C : Type uC} [Category.{vC} C]
    {D : Type uD} [Category.{vD} D]
    {E : Type uE} [Category.{vE} E]
    (F : C ⥤ D) (G : D ⥤ E) :
    (F ⋙ G).toPseudofunctor = F.toPseudofunctor.comp G.toPseudofunctor := by
  apply Pseudofunctor.eq_of_toPrelaxFunctor_eq_of_isLocallyDiscrete
  apply PrelaxFunctor.ext'
  · rfl
  · intro X Y f
    exact HEq.rfl
  · intro X Y f g η
    exact heq_of_eq (Subsingleton.elim _ _)

/-- Canonical product comparison from the product of locally discrete bicategories to the locally
discrete bicategory on the product category. -/
def locallyDiscreteProd (C : Type uC) [Category.{vC} C]
    (D : Type uD) [Category.{vD} D] :
    LocallyDiscrete C × LocallyDiscrete D ⥤ᵖ LocallyDiscrete (C × D) :=
  (𝟭 (C × D)).toLocallyDiscretePseudofunctor₂

@[simp]
theorem locallyDiscreteProd_obj
    (C : Type uC) [Category.{vC} C] (D : Type uD) [Category.{vD} D]
    (X : LocallyDiscrete C × LocallyDiscrete D) :
    (locallyDiscreteProd C D).obj X = .mk (X.1.as, X.2.as) :=
  rfl

@[simp]
theorem locallyDiscreteProd_map
    (C : Type uC) [Category.{vC} C] (D : Type uD) [Category.{vD} D]
    {X Y : LocallyDiscrete C × LocallyDiscrete D} (f : X ⟶ Y) :
    ((locallyDiscreteProd C D).map f).as = (f.1.as, f.2.as) :=
  rfl

/-- The binary lift is the canonical product comparison followed by the unary locally discrete
lift of the bifunctor. -/
theorem toLocallyDiscretePseudofunctor₂_eq_prod_comp (F : C × D ⥤ E) :
    F.toLocallyDiscretePseudofunctor₂ =
      (locallyDiscreteProd C D).comp F.toPseudofunctor := by
  apply Pseudofunctor.eq_of_toPrelaxFunctor_eq_of_isLocallyDiscrete
  apply PrelaxFunctor.ext'
  · rfl
  · intro X Y f
    exact HEq.rfl
  · intro X Y f g η
    exact heq_of_eq (Subsingleton.elim _ _)

/-- Canonical comparison from a right-associated triple product of locally discrete bicategories
to the locally discrete bicategory on the corresponding product category. -/
def locallyDiscreteProd₃
    (C : Type uC) [Category.{vC} C]
    (D : Type uD) [Category.{vD} D]
    (E : Type uE) [Category.{vE} E] :
    LocallyDiscrete C × LocallyDiscrete D × LocallyDiscrete E ⥤ᵖ
      LocallyDiscrete (C × D × E) :=
  (Pseudofunctor.prodMap (Pseudofunctor.id (LocallyDiscrete C))
      (locallyDiscreteProd D E)).comp
    (locallyDiscreteProd C (D × E))

/-- Lift an ordinary functor of three right-associated variables to locally discrete
bicategories. -/
def toLocallyDiscretePseudofunctor₃
    {C : Type uC} [Category.{vC} C]
    {D : Type uD} [Category.{vD} D]
    {E : Type uE} [Category.{vE} E]
    {H : Type uH} [Category.{vH} H]
    (F : C × D × E ⥤ H) :
    LocallyDiscrete C × LocallyDiscrete D × LocallyDiscrete E ⥤ᵖ LocallyDiscrete H :=
  (locallyDiscreteProd₃ C D E).comp F.toPseudofunctor

@[simp]
theorem toLocallyDiscretePseudofunctor₃_obj
    {C : Type uC} [Category.{vC} C]
    {D : Type uD} [Category.{vD} D]
    {E : Type uE} [Category.{vE} E]
    {H : Type uH} [Category.{vH} H]
    (F : C × D × E ⥤ H)
    (X : LocallyDiscrete C × LocallyDiscrete D × LocallyDiscrete E) :
    F.toLocallyDiscretePseudofunctor₃.obj X =
      .mk (F.obj (X.1.as, X.2.1.as, X.2.2.as)) :=
  rfl

theorem toPseudofunctor_comp_obj
    {C : Type uC} [Category.{vC} C]
    {D : Type uD} [Category.{vD} D]
    {E : Type uE} [Category.{vE} E]
    (F : C ⥤ D) (G : D ⥤ E) (X : LocallyDiscrete C) :
    (F.toPseudofunctor.comp G.toPseudofunctor).obj X = .mk (G.obj (F.obj X.as)) :=
  rfl

theorem toPseudofunctor_comp_map
    {C : Type uC} [Category.{vC} C]
    {D : Type uD} [Category.{vD} D]
    {E : Type uE} [Category.{vE} E]
    (F : C ⥤ D) (G : D ⥤ E) {X Y : LocallyDiscrete C} (f : X ⟶ Y) :
    ((F.toPseudofunctor.comp G.toPseudofunctor).map f).as = G.map (F.map f.as) :=
  rfl

end Functor

namespace NatTrans

section Unary

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {F G : C ⥤ D}

/-- Lift an ordinary natural transformation to a strong transformation between the corresponding
locally discrete pseudofunctors. -/
def toLocallyDiscreteStrongTrans (α : F ⟶ G) :
    F.toPseudofunctor ⟶ G.toPseudofunctor where
  app X := (α.app X.as).toLoc
  naturality f := eqToIso (by
    apply Discrete.ext
    simp only [Functor.toPseudofunctor_map]
    exact α.naturality f.as)

@[simp]
theorem toLocallyDiscreteStrongTrans_app (α : F ⟶ G) (X : LocallyDiscrete C) :
    (α.toLocallyDiscreteStrongTrans.app X).as = α.app X.as :=
  rfl

end Unary

section Binary

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {E : Type uE} [Category.{vE} E]
variable {F G : C × D ⥤ E}

/-- Binary-domain version of `NatTrans.toLocallyDiscreteStrongTrans`. -/
def toLocallyDiscreteStrongTrans₂ (α : F ⟶ G) :
    F.toLocallyDiscretePseudofunctor₂ ⟶ G.toLocallyDiscretePseudofunctor₂ where
  app X := (α.app (X.1.as, X.2.as)).toLoc
  naturality f := eqToIso (by
    apply Discrete.ext
    simp)

@[simp]
theorem toLocallyDiscreteStrongTrans₂_app (α : F ⟶ G)
    (X : LocallyDiscrete C × LocallyDiscrete D) :
    (α.toLocallyDiscreteStrongTrans₂.app X).as = α.app (X.1.as, X.2.as) :=
  rfl

end Binary

end NatTrans

namespace NatIso

section Unary

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {F G : C ⥤ D}

/-- Lift an ordinary natural isomorphism to an adjoint equivalence between locally discrete
pseudofunctors. -/
def toLocallyDiscreteEquivalence (e : F ≅ G) :
    Bicategory.Equivalence F.toPseudofunctor G.toPseudofunctor :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (show 𝟙 F.toPseudofunctor ≅
        e.hom.toLocallyDiscreteStrongTrans ≫ e.inv.toLocallyDiscreteStrongTrans from
      Pseudofunctor.StrongTrans.isoMk (fun X => eqToIso (by
        apply Discrete.ext
        change 𝟙 (F.obj X.as) = e.hom.app X.as ≫ e.inv.app X.as
        exact (e.hom_inv_id_app X.as).symm)))
    (show e.inv.toLocallyDiscreteStrongTrans ≫ e.hom.toLocallyDiscreteStrongTrans ≅
        𝟙 G.toPseudofunctor from
      Pseudofunctor.StrongTrans.isoMk (fun X => eqToIso (by
        apply Discrete.ext
        change e.inv.app X.as ≫ e.hom.app X.as = 𝟙 (G.obj X.as)
        exact e.inv_hom_id_app X.as)))

@[simp]
theorem toLocallyDiscreteEquivalence_hom (e : F ≅ G) :
    (NatIso.toLocallyDiscreteEquivalence e).hom = e.hom.toLocallyDiscreteStrongTrans :=
  rfl

@[simp]
theorem toLocallyDiscreteEquivalence_inv (e : F ≅ G) :
    (NatIso.toLocallyDiscreteEquivalence e).inv = e.inv.toLocallyDiscreteStrongTrans :=
  rfl

end Unary

section Binary

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {E : Type uE} [Category.{vE} E]
variable {F G : C × D ⥤ E}

/-- Binary-domain version of `NatIso.toLocallyDiscreteEquivalence`. -/
def toLocallyDiscreteEquivalence₂ (e : F ≅ G) :
    Bicategory.Equivalence F.toLocallyDiscretePseudofunctor₂
      G.toLocallyDiscretePseudofunctor₂ :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (show 𝟙 F.toLocallyDiscretePseudofunctor₂ ≅
        e.hom.toLocallyDiscreteStrongTrans₂ ≫ e.inv.toLocallyDiscreteStrongTrans₂ from
      Pseudofunctor.StrongTrans.isoMk (fun X => eqToIso (by
        apply Discrete.ext
        change 𝟙 (F.obj (X.1.as, X.2.as)) =
          e.hom.app (X.1.as, X.2.as) ≫ e.inv.app (X.1.as, X.2.as)
        exact (e.hom_inv_id_app (X.1.as, X.2.as)).symm)))
    (show e.inv.toLocallyDiscreteStrongTrans₂ ≫ e.hom.toLocallyDiscreteStrongTrans₂ ≅
        𝟙 G.toLocallyDiscretePseudofunctor₂ from
      Pseudofunctor.StrongTrans.isoMk (fun X => eqToIso (by
        apply Discrete.ext
        change e.inv.app (X.1.as, X.2.as) ≫ e.hom.app (X.1.as, X.2.as) =
          𝟙 (G.obj (X.1.as, X.2.as))
        exact e.inv_hom_id_app (X.1.as, X.2.as))))

@[simp]
theorem toLocallyDiscreteEquivalence₂_hom (e : F ≅ G) :
    (NatIso.toLocallyDiscreteEquivalence₂ e).hom = e.hom.toLocallyDiscreteStrongTrans₂ :=
  rfl

@[simp]
theorem toLocallyDiscreteEquivalence₂_inv (e : F ≅ G) :
    (NatIso.toLocallyDiscreteEquivalence₂ e).inv = e.inv.toLocallyDiscreteStrongTrans₂ :=
  rfl

end Binary

section Ternary

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {E : Type uE} [Category.{vE} E]
variable {H : Type uH} [Category.{vH} H]
variable {F G : C × D × E ⥤ H}

/-- Lift a natural isomorphism of three-variable functors to an adjoint equivalence between the
corresponding locally discrete pseudofunctors. -/
def toLocallyDiscreteEquivalence₃ (e : F ≅ G) :
    Bicategory.Equivalence F.toLocallyDiscretePseudofunctor₃
      G.toLocallyDiscretePseudofunctor₃ :=
  Pseudofunctor.equivPfWhiskerLeft (Functor.locallyDiscreteProd₃ C D E)
    (NatIso.toLocallyDiscreteEquivalence e)

@[simp]
theorem toLocallyDiscreteEquivalence₃_hom (e : F ≅ G) :
    (NatIso.toLocallyDiscreteEquivalence₃ e).hom =
      Pseudofunctor.pfWhiskerLeft (Functor.locallyDiscreteProd₃ C D E)
        e.hom.toLocallyDiscreteStrongTrans :=
  rfl

@[simp]
theorem toLocallyDiscreteEquivalence₃_inv (e : F ≅ G) :
    (NatIso.toLocallyDiscreteEquivalence₃ e).inv =
      Pseudofunctor.pfWhiskerLeft (Functor.locallyDiscreteProd₃ C D E)
        e.inv.toLocallyDiscreteStrongTrans :=
  rfl

end Ternary

end NatIso

end CategoryTheory
