/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Map2Iso
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Complete chosen conjugate mates under a weak pseudofunctor

The mapped adjunctions retain their actual unit and counit. The complete
conjugate and its inverse commute with mapping, including all mapId and
mapComp factors used to transport those two original adjunctions.
-/

set_option autoImplicit false

@[expose] public section

namespace CategoryTheory.Pseudofunctor

open Category Bicategory

universe wD vD uD wE vE uE

variable {D : Type uD} [Bicategory.{wD, vD} D]
  {E : Type uE} [Bicategory.{wE, vE} E]

/-- Mapping a chosen conjugate preserves both original adjunction caps,
with their genuine weak unit and compositor comparisons. -/
theorem mapConjugateEquiv (K : D ⥤ᵖ E) {a b : D}
    {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a}
    (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (phi : l₂ ⟶ l₁) :
    conjugateEquiv (K.mapAdjunction adj₁) (K.mapAdjunction adj₂) (K.map₂ phi) =
      K.map₂ (conjugateEquiv adj₁ adj₂ phi) := by
  let beta := (ρ_ (K.map r₁)).inv ≫ K.map r₁ ◁ (K.mapId a).inv ≫
    K.map r₁ ◁ K.map₂ adj₂.unit ≫ K.map r₁ ◁ (K.mapComp l₂ r₂).hom ≫
    K.map r₁ ◁ (K.map₂ phi ▷ K.map r₂) ≫
    (α_ (K.map r₁) (K.map l₁) (K.map r₂)).inv ≫
    (K.mapComp r₁ l₁).inv ▷ K.map r₂ ≫ K.map₂ adj₁.counit ▷ K.map r₂ ≫
    (K.mapId b).hom ▷ K.map r₂ ≫ (λ_ (K.map r₂)).hom
  calc
    _ = beta := by
      simp only [beta, conjugateEquiv_apply', mapAdjunction_unit, mapAdjunction_counit,
        whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    _ = _ := by
      simp only [beta, conjugateEquiv_apply', PrelaxFunctor.map₂_comp,
        map₂_whisker_left, map₂_whisker_right, map₂_associator_inv,
        map₂_rightUnitor_inv, map₂_left_unitor, assocRHS, rightUnitorRHS,
        Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv,
        whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc,
        whiskerLeft_inv_hom_assoc]

/-- The inverse chosen conjugate is preserved using the same actual
mapped adjunctions; no new choice of unit or counit is made. -/
theorem mapConjugateEquiv_symm (K : D ⥤ᵖ E) {a b : D}
    {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a}
    (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (psi : r₁ ⟶ r₂) :
    (conjugateEquiv (K.mapAdjunction adj₁) (K.mapAdjunction adj₂)).symm (K.map₂ psi) =
      K.map₂ ((conjugateEquiv adj₁ adj₂).symm psi) := by
  apply (conjugateEquiv (K.mapAdjunction adj₁) (K.mapAdjunction adj₂)).injective
  simp only [mapConjugateEquiv, Equiv.apply_symm_apply]

/-- The entire chosen conjugate Iso, including its inverse direction,
commutes with the complete weak pseudofunctor image. -/
theorem mapConjugateIsoEquiv (K : D ⥤ᵖ E) {a b : D}
    {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a}
    (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (i : l₂ ≅ l₁) :
    conjugateIsoEquiv (K.mapAdjunction adj₁) (K.mapAdjunction adj₂) (K.map₂Iso i) =
      K.map₂Iso (conjugateIsoEquiv adj₁ adj₂ i) := by
  apply Iso.ext
  exact mapConjugateEquiv K adj₁ adj₂ i.hom

/-- The full inverse conjugate Iso uses both original chosen adjunctions
and preserves the whole original right-adjoint comparison. -/
theorem mapConjugateIsoEquiv_symm (K : D ⥤ᵖ E) {a b : D}
    {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a}
    (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (i : r₁ ≅ r₂) :
    (conjugateIsoEquiv (K.mapAdjunction adj₁) (K.mapAdjunction adj₂)).symm (K.map₂Iso i) =
      K.map₂Iso ((conjugateIsoEquiv adj₁ adj₂).symm i) := by
  apply Iso.ext
  exact mapConjugateEquiv_symm K adj₁ adj₂ i.hom

end CategoryTheory.Pseudofunctor

#print axioms CategoryTheory.Pseudofunctor.mapConjugateEquiv
#print axioms CategoryTheory.Pseudofunctor.mapConjugateEquiv_symm
#print axioms CategoryTheory.Pseudofunctor.mapConjugateIsoEquiv
#print axioms CategoryTheory.Pseudofunctor.mapConjugateIsoEquiv_symm
