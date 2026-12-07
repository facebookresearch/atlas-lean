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

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Coherence.Unit

/-! Mapping an identity-component square preserves both chosen unit and composition comparisons. -/

@[expose] public section

namespace CategoryTheory.Pseudofunctor

open Category Bicategory

universe wA vA uA wC vC uC

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {C : Type uC} [Bicategory.{wC, vC} C]

/-- The full mapped identity-component square, with both actual mapId and mapComp fields. -/
theorem mappedIdentitySquare (K : A ⥤ᵖ C) {X Y : A} {s t : X ⟶ Y} (k : s ≅ t) :
    whiskerLeftIso (K.map s) (K.mapId Y).symm ≪≫
        ((K.mapComp s (𝟙 Y)).symm ≪≫
          K.map₂Iso (ρ_ s ≪≫ k ≪≫ (λ_ t).symm) ≪≫
          K.mapComp (𝟙 X) t) ≪≫
        whiskerRightIso (K.mapId X) (K.map t) =
      ρ_ (K.map s) ≪≫ K.map₂Iso k ≪≫ (λ_ (K.map t)).symm := by
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerRightIso_hom, map₂Iso_hom', Category.assoc]
  rw [K.map₂_comp, K.map₂_comp, K.map₂_right_unitor, K.map₂_leftUnitor_inv]
  simp only [leftUnitorRHS, Iso.trans_inv,
    Bicategory.whiskerRightIso_inv, Category.assoc, Iso.inv_hom_id_assoc,
    Bicategory.whiskerLeft_inv_hom_assoc, Bicategory.inv_hom_whiskerRight,
    Category.comp_id]


end CategoryTheory.Pseudofunctor
