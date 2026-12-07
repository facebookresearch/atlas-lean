/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.LeftComposition
public import MathlibExt.CategoryTheory.Bicategory.Equivalence.SymmInvolution

/-! Whole chosen adjoint equivalences under identity, symmetry and endpoint transport. -/

@[expose] public section

namespace CategoryTheory.Pseudofunctor

open Bicategory
open scoped Pseudofunctor.StrongTrans

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

variable {A : Type u₁} [Bicategory.{w₁, v₁} A]
  {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C]

/-- Equal precomposition functors retain the entire chosen whiskered equivalence. -/
theorem equivPfWhiskerLeft_heq_of_eq (F₀ F₁ : A ⥤ᵖ B) (hF : F₀ = F₁)
    {P Q : B ⥤ᵖ C} (E : Bicategory.Equivalence P Q) :
    HEq (equivPfWhiskerLeft F₀ E) (equivPfWhiskerLeft F₁ E) := by
  subst hF
  rfl

/-- Left precomposition preserves the entire given inverse adjoint equivalence. -/
theorem equivPfWhiskerLeft_symm (F : A ⥤ᵖ B)
    {P Q : B ⥤ᵖ C} (E : Bicategory.Equivalence P Q) :
    (equivPfWhiskerLeft F E).symm' = equivPfWhiskerLeft F E.symm' := by
  cases E
  rfl

/-- Transporting both endpoints retains the entire supplied pseudofunctor equivalence. -/
theorem transport_equivalence_heq {P₀ P₁ Q₀ Q₁ : A ⥤ᵖ B}
    (hP : P₀ = P₁) (hQ : Q₀ = Q₁) (E : Bicategory.Equivalence P₁ Q₁) :
    HEq (hP ▸ hQ ▸ E : Bicategory.Equivalence P₀ Q₀) E := by
  subst hP
  subst hQ
  rfl

/-- Whiskering a transported inverse retains the entire original chosen whiskered inverse. -/
theorem equivPfWhiskerLeft_symm_transport_heq (F : A ⥤ᵖ B)
    {P₀ P₁ Q₀ Q₁ : B ⥤ᵖ C} (hP : P₀ = P₁) (hQ : Q₀ = Q₁)
    (E : Bicategory.Equivalence P₁ Q₁) :
    HEq (equivPfWhiskerLeft F (hP ▸ hQ ▸ E : Bicategory.Equivalence P₀ Q₀).symm')
      (equivPfWhiskerLeft F E.symm') := by
  subst hP
  subst hQ
  rfl

/-- Identity precomposition retains the entire equivalence and both chosen adjoint caps. -/
theorem equivPfWhiskerLeft_id_heq {P Q : A ⥤ᵖ B} (E : Bicategory.Equivalence P Q) :
    HEq (equivPfWhiskerLeft (Pseudofunctor.id A) E) E := by
  have hP := Pseudofunctor.id_comp' P
  have hQ := Pseudofunctor.id_comp' Q
  have hHom : HEq (equivPfWhiskerLeft (Pseudofunctor.id A) E).hom E.hom :=
    StrongTrans.st_hext hP hQ HEq.rfl HEq.rfl
  have hInv : HEq (equivPfWhiskerLeft (Pseudofunctor.id A) E).inv E.inv :=
    StrongTrans.st_hext hQ hP HEq.rfl HEq.rfl
  have hUnitSource : HEq (𝟙 ((Pseudofunctor.id A).comp P)) (𝟙 P) :=
    StrongTrans.st_hext hP hP HEq.rfl HEq.rfl
  have hUnitTarget :
      HEq ((equivPfWhiskerLeft (Pseudofunctor.id A) E).hom ≫
        (equivPfWhiskerLeft (Pseudofunctor.id A) E).inv) (E.hom ≫ E.inv) :=
    StrongTrans.st_hext hP hP HEq.rfl HEq.rfl
  have hCounitSource :
      HEq ((equivPfWhiskerLeft (Pseudofunctor.id A) E).inv ≫
        (equivPfWhiskerLeft (Pseudofunctor.id A) E).hom) (E.inv ≫ E.hom) :=
    StrongTrans.st_hext hQ hQ HEq.rfl HEq.rfl
  have hCounitTarget : HEq (𝟙 ((Pseudofunctor.id A).comp Q)) (𝟙 Q) :=
    StrongTrans.st_hext hQ hQ HEq.rfl HEq.rfl
  have hUnit := @StrongTrans.Hom.hext_at_functors A _ B _
    ((Pseudofunctor.id A).comp P) P ((Pseudofunctor.id A).comp P) P
    hP hP _ _ _ _ hUnitSource hUnitTarget
    (equivPfWhiskerLeft (Pseudofunctor.id A) E).unit.hom E.unit.hom (fun _ => HEq.rfl)
  have hCounit := @StrongTrans.Hom.hext_at_functors A _ B _
    ((Pseudofunctor.id A).comp Q) Q ((Pseudofunctor.id A).comp Q) Q
    hQ hQ _ _ _ _ hCounitSource hCounitTarget
    (equivPfWhiskerLeft (Pseudofunctor.id A) E).counit.hom E.counit.hom (fun _ => HEq.rfl)
  exact Bicategory.Equivalence.heq_of_hom_fields hP hQ
    (equivPfWhiskerLeft (Pseudofunctor.id A) E) E hHom hInv hUnit hCounit

end CategoryTheory.Pseudofunctor
