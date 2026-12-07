/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod.Equivalence

open CategoryTheory Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

namespace MathlibExtTest.CategoryTheory.Bicategory.Pseudofunctor.ProdEquivalence

universe uA vA wA uB vB wB uC vC wC uD vD wD

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {D : Type uD} [Bicategory.{wD, vD} D]

section MappedSection

variable (P : (A × B) ⥤ᵖ C) {s t : A} (e : Bicategory.SpecifiedEquivalence s t)

example : Bicategory.Equivalence
    ((Bicategory.Prod.sectR s B).toPseudofunctor.comp P)
    ((Bicategory.Prod.sectR t B).toPseudofunctor.comp P) :=
  Bicategory.Prod.sectRMapEquivalence P e

example : (Bicategory.Prod.sectRMapEquivalence P e).hom =
    pfWhiskerRight (Bicategory.Prod.sectRStrongTrans (C := B) e.hom) P := rfl

example (Y : B) : (Bicategory.Prod.sectRMapEquivalence P e).hom.app Y =
    P.map (Prod.mkHom e.hom (𝟙 Y)) :=
  Bicategory.Prod.sectRMapEquivalence_hom_app P e Y

example (Y : B) : (Bicategory.Prod.sectRMapEquivalence P e).inv.app Y =
    P.map (Prod.mkHom e.inv (𝟙 Y)) :=
  Bicategory.Prod.sectRMapEquivalence_inv_app P e Y

end MappedSection

section Product

variable {F₀ F₁ : A ⥤ᵖ B} {G₀ G₁ : C ⥤ᵖ D}
  (e : Bicategory.Equivalence F₀ F₁) (k : Bicategory.Equivalence G₀ G₁)

example : Bicategory.Equivalence (prodMap F₀ G₀) (prodMap F₁ G₁) := equivProdMap e k

example : (equivProdMap e k).hom = Pseudofunctor.StrongTrans.prod e.hom k.hom :=
  equivProdMap_hom e k

example (X : A × C) : (equivProdMap e k).hom.app X = (e.hom.app X.1, k.hom.app X.2) :=
  equivProdMap_hom_app e k X

end Product

#print axioms CategoryTheory.Bicategory.Prod.sectRMapEquivalence
#print axioms CategoryTheory.Pseudofunctor.equivProdMap

end MathlibExtTest.CategoryTheory.Bicategory.Pseudofunctor.ProdEquivalence
