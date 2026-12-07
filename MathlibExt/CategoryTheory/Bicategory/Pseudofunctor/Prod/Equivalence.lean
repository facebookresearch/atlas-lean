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

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod.StrongTrans
public import MathlibExt.CategoryTheory.Bicategory.Biequivalence
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.PointwiseInverse
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.App
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod

/-!
# Equivalences of product pseudofunctors and mapped sections

Specified equivalences of fixed left factors induce equivalences of their
mapped right sections. Whole equivalences of pseudofunctors also multiply
componentwise, retaining their chosen pointwise inverse data.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe wA wB wC vA vB vC uA uB uC

namespace Bicategory.Prod

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {C : Type uC} [Bicategory.{wC, vC} C]

/-- Mapping a specified equivalence of fixed left factors through an arbitrary
pseudofunctor gives a full equivalence of the corresponding right sections.
The mapped identity and compositor caps remain in the pointwise unit and
counit data assembled by `StrongTrans.pointwiseEquivalence`. -/
def sectRMapEquivalence (P : (A × B) ⥤ᵖ C)
    {s t : A} (k : Bicategory.SpecifiedEquivalence s t) :
    Bicategory.Equivalence
      ((sectR s B).toPseudofunctor.comp P)
      ((sectR t B).toPseudofunctor.comp P) :=
  StrongTrans.pointwiseEquivalence
    (Pseudofunctor.pfWhiskerRight
      (sectRStrongTrans (C := B) k.hom) P)
    (fun Y =>
      (P.mapSpecifiedEquivalence
        (k.prod (Bicategory.SpecifiedEquivalence.id Y))).adjointify)
    (fun _ => rfl)

@[simp]
theorem sectRMapEquivalence_hom_app (P : (A × B) ⥤ᵖ C)
    {s t : A} (k : Bicategory.SpecifiedEquivalence s t) (Y : B) :
    (sectRMapEquivalence P k).hom.app Y =
      P.map (Prod.mkHom k.hom (𝟙 Y)) :=
  rfl

@[simp]
theorem sectRMapEquivalence_inv_app (P : (A × B) ⥤ᵖ C)
    {s t : A} (k : Bicategory.SpecifiedEquivalence s t) (Y : B) :
    (sectRMapEquivalence P k).inv.app Y =
      P.map (Prod.mkHom k.inv (𝟙 Y)) :=
  rfl

end Bicategory.Prod

namespace Pseudofunctor

universe wD vD uD

section ProductEquivalences

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {C : Type uC} [Bicategory.{wC, vC} C]
variable {D : Type uD} [Bicategory.{wD, vD} D]

/-- The product of two whole equivalences of pseudofunctors.  Its forward
strong transformation is the native product of the supplied forward strong
transformations, and its pointwise inverse data are the products of the
supplied pointwise equivalences. -/
def equivProdMap {F₀ F₁ : A ⥤ᵖ B} {G₀ G₁ : C ⥤ᵖ D}
    (e : Bicategory.Equivalence F₀ F₁)
    (k : Bicategory.Equivalence G₀ G₁) :
    Bicategory.Equivalence
      (Pseudofunctor.prodMap F₀ G₀)
      (Pseudofunctor.prodMap F₁ G₁) :=
  Pseudofunctor.StrongTrans.pointwiseEquivalence
    (Pseudofunctor.StrongTrans.prod e.hom k.hom)
    (fun X =>
      ((Bicategory.Equivalence.appEquiv e X.1).toSpecified.prod
        (Bicategory.Equivalence.appEquiv k X.2).toSpecified).adjointify)
    (fun _ => rfl)

/-- The forward strong transformation of the product equivalence is the
literal product of the two supplied forward transformations. -/
@[simp]
theorem equivProdMap_hom {F₀ F₁ : A ⥤ᵖ B} {G₀ G₁ : C ⥤ᵖ D}
    (e : Bicategory.Equivalence F₀ F₁)
    (k : Bicategory.Equivalence G₀ G₁) :
    (equivProdMap e k).hom =
      Pseudofunctor.StrongTrans.prod e.hom k.hom :=
  rfl

/-- Object component of the forward strong transformation of a product
equivalence. -/
theorem equivProdMap_hom_app {F₀ F₁ : A ⥤ᵖ B} {G₀ G₁ : C ⥤ᵖ D}
    (e : Bicategory.Equivalence F₀ F₁)
    (k : Bicategory.Equivalence G₀ G₁) (X : A × C) :
    (equivProdMap e k).hom.app X =
      (e.hom.app X.1, k.hom.app X.2) :=
  rfl

end ProductEquivalences

end Pseudofunctor

end CategoryTheory
