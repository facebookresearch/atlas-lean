/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Bicategory.Equivalence.SymmInvolution
import MathlibExt.CategoryTheory.Bicategory.Equivalence.WholeExt
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTrans.WholeHomExt
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.LeftComposition
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.LeftIdentity

/-!
# Involution, whole-record extensionality and left precomposition

Taking the chosen adjoint inverse of an equivalence twice returns the original
equivalence. A whole equivalence is determined, up to heterogeneous equality, by
equal endpoints together with its hom, its inverse and both adjoint cap maps; a
whole modification is likewise determined by its components across equal
pseudofunctor and transformation endpoints. Left precomposition by a
pseudofunctor is compatible with composition of the precomposing pseudofunctors,
with equality and two-endpoint transport of its argument, with the chosen
inverse, and with the identity pseudofunctor, which returns the entire
equivalence and both of its adjoint caps.
-/

namespace CategoryTheory.Pseudofunctor.LeftIdentityFamilyOrdinaryClient

open Bicategory
open scoped Pseudofunctor.StrongTrans

universe w v u w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

section Plain

variable {C : Type u} [Bicategory.{w, v} C]

example {a b : C} (E : Bicategory.Equivalence a b) : E.symm'.symm' = E :=
  Bicategory.Equivalence.symm'_symm' E

example {a₀ a₁ b₀ b₁ : C} (ha : a₀ = a₁) (hb : b₀ = b₁)
    (E₀ : Bicategory.Equivalence a₀ b₀) (E₁ : Bicategory.Equivalence a₁ b₁)
    (hHom : HEq E₀.hom E₁.hom) (hInv : HEq E₀.inv E₁.inv)
    (hUnit : HEq E₀.unit.hom E₁.unit.hom)
    (hCounit : HEq E₀.counit.hom E₁.counit.hom) :
    HEq E₀ E₁ :=
  Bicategory.Equivalence.heq_of_hom_fields ha hb E₀ E₁ hHom hInv hUnit hCounit

end Plain

section Pseudofunctors

variable {A : Type u₁} [Bicategory.{w₁, v₁} A]
  {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C]
  {D : Type u₄} [Bicategory.{w₄, v₄} D]

example {P₀ P₁ Q₀ Q₁ : A ⥤ᵖ D} (hP : P₀ = P₁) (hQ : Q₀ = Q₁)
    {η₀ θ₀ : P₀ ⟶ Q₀} {η₁ θ₁ : P₁ ⟶ Q₁}
    (hη : HEq η₀ η₁) (hθ : HEq θ₀ θ₁)
    (Γ₀ : η₀ ⟶ θ₀) (Γ₁ : η₁ ⟶ θ₁)
    (hApp : ∀ a : A, HEq (Γ₀.as.app a) (Γ₁.as.app a)) :
    HEq Γ₀ Γ₁ :=
  StrongTrans.Hom.hext_at_functors hP hQ hη hθ Γ₀ Γ₁ hApp

example (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) {P Q : C ⥤ᵖ D} (E : Bicategory.Equivalence P Q) :
    HEq (equivPfWhiskerLeft F (equivPfWhiskerLeft G E))
      (equivPfWhiskerLeft (F.comp G) E) :=
  equivPfWhiskerLeft_comp_heq F G E

example (F₀ F₁ : A ⥤ᵖ B) (hF : F₀ = F₁)
    {P Q : B ⥤ᵖ C} (E : Bicategory.Equivalence P Q) :
    HEq (equivPfWhiskerLeft F₀ E) (equivPfWhiskerLeft F₁ E) :=
  equivPfWhiskerLeft_heq_of_eq F₀ F₁ hF E

example (F : A ⥤ᵖ B) {P Q : B ⥤ᵖ C} (E : Bicategory.Equivalence P Q) :
    (equivPfWhiskerLeft F E).symm' = equivPfWhiskerLeft F E.symm' :=
  equivPfWhiskerLeft_symm F E

example {P₀ P₁ Q₀ Q₁ : A ⥤ᵖ B} (hP : P₀ = P₁) (hQ : Q₀ = Q₁)
    (E : Bicategory.Equivalence P₁ Q₁) :
    HEq (hP ▸ hQ ▸ E : Bicategory.Equivalence P₀ Q₀) E :=
  transport_equivalence_heq hP hQ E

example (F : A ⥤ᵖ B) {P₀ P₁ Q₀ Q₁ : B ⥤ᵖ C} (hP : P₀ = P₁) (hQ : Q₀ = Q₁)
    (E : Bicategory.Equivalence P₁ Q₁) :
    HEq (equivPfWhiskerLeft F (hP ▸ hQ ▸ E : Bicategory.Equivalence P₀ Q₀).symm')
      (equivPfWhiskerLeft F E.symm') :=
  equivPfWhiskerLeft_symm_transport_heq F hP hQ E

example {P Q : A ⥤ᵖ B} (E : Bicategory.Equivalence P Q) :
    HEq (equivPfWhiskerLeft (Pseudofunctor.id A) E) E :=
  equivPfWhiskerLeft_id_heq E

end Pseudofunctors

#print axioms CategoryTheory.Bicategory.Equivalence.symm'_symm'
#print axioms CategoryTheory.Bicategory.Equivalence.heq_of_hom_fields
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.Hom.hext_at_functors
#print axioms CategoryTheory.Pseudofunctor.equivPfWhiskerLeft_comp_heq
#print axioms CategoryTheory.Pseudofunctor.equivPfWhiskerLeft_id_heq

end CategoryTheory.Pseudofunctor.LeftIdentityFamilyOrdinaryClient
