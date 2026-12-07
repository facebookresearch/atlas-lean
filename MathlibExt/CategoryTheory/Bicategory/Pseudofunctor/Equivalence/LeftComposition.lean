/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Whiskering
public import MathlibExt.CategoryTheory.Bicategory.Equivalence.WholeExt
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTrans
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTrans.WholeHomExt

/-! Whole chosen equivalences under repeated left precomposition. -/

@[expose] public section

namespace CategoryTheory.Pseudofunctor

open Bicategory
open scoped Pseudofunctor.StrongTrans

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {A : Type u₁} [Bicategory.{w₁, v₁} A]
  {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C]
  {D : Type u₄} [Bicategory.{w₄, v₄} D]

/-- Two left precompositions retain the entire same chosen adjoint equivalence. -/
theorem equivPfWhiskerLeft_comp_heq (F : A ⥤ᵖ B) (G : B ⥤ᵖ C)
    {P Q : C ⥤ᵖ D} (E : Bicategory.Equivalence P Q) :
    HEq (equivPfWhiskerLeft F (equivPfWhiskerLeft G E))
      (equivPfWhiskerLeft (F.comp G) E) := by
  have hHom := (pfWhiskerLeft_comp_pf (F := F) (G := G) E.hom).symm
  have hInv := (pfWhiskerLeft_comp_pf (F := F) (G := G) E.inv).symm
  have hUnitSource := (pfWhiskerLeft_comp_pf (F := F) (G := G) (𝟙 P)).symm
  have hUnitTarget := (pfWhiskerLeft_comp_pf (F := F) (G := G) (E.hom ≫ E.inv)).symm
  have hCounitSource := (pfWhiskerLeft_comp_pf (F := F) (G := G) (E.inv ≫ E.hom)).symm
  have hCounitTarget := (pfWhiskerLeft_comp_pf (F := F) (G := G) (𝟙 Q)).symm
  have hUnit := @StrongTrans.Hom.hext_at_functors A _ D _
    (F.comp (G.comp P)) ((F.comp G).comp P)
    (F.comp (G.comp P)) ((F.comp G).comp P)
    (comp_assoc F G P).symm (comp_assoc F G P).symm
    _ _ _ _ hUnitSource hUnitTarget
    (equivPfWhiskerLeft F (equivPfWhiskerLeft G E)).unit.hom
    (equivPfWhiskerLeft (F.comp G) E).unit.hom (fun _ => HEq.rfl)
  have hCounit := @StrongTrans.Hom.hext_at_functors A _ D _
    (F.comp (G.comp Q)) ((F.comp G).comp Q)
    (F.comp (G.comp Q)) ((F.comp G).comp Q)
    (comp_assoc F G Q).symm (comp_assoc F G Q).symm
    _ _ _ _ hCounitSource hCounitTarget
    (equivPfWhiskerLeft F (equivPfWhiskerLeft G E)).counit.hom
    (equivPfWhiskerLeft (F.comp G) E).counit.hom (fun _ => HEq.rfl)
  exact Bicategory.Equivalence.heq_of_hom_fields
    (comp_assoc F G P).symm (comp_assoc F G Q).symm
    (equivPfWhiskerLeft F (equivPfWhiskerLeft G E))
    (equivPfWhiskerLeft (F.comp G) E) hHom hInv hUnit hCounit

end CategoryTheory.Pseudofunctor
