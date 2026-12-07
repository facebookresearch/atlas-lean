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

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Isomorphism transport of a right adjoint

For an adjunction f ⊣ g and an isomorphism g' ≅ g, retain f and replace
the right adjoint by g'. The unit and counit are the corresponding literal
whiskered composites. No invertibility of the original unit or counit is
required.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.Adjunction

open CategoryTheory Category Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}
  {f : a ⟶ b} {g g' : b ⟶ a}

/-- Transport an adjunction to an isomorphic right adjoint.
The isomorphism points from the new right adjoint to the original one. -/
@[simps unit counit]
def ofIsoRight (adj : f ⊣ g) (e : g' ≅ g) : f ⊣ g' where
  unit := adj.unit ≫ f ◁ e.inv
  counit := e.hom ▷ f ≫ adj.counit
  left_triangle := by
    have key : leftZigzag (adj.unit ≫ f ◁ e.inv) (e.hom ▷ f ≫ adj.counit) =
        leftZigzag adj.unit adj.counit := by
      simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.refl_iso,
        BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso,
        Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom,
        id_whiskerRight, Category.comp_id, Category.assoc,
        comp_whiskerRight, whiskerLeft_comp]
      rw [associator_naturality_middle_assoc]
      simp only [← Bicategory.whiskerLeft_comp_assoc, ← Bicategory.comp_whiskerRight,
        Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id, Category.id_comp]
    rw [key, adj.left_triangle]
  right_triangle := by
    have key : rightZigzag (adj.unit ≫ f ◁ e.inv) (e.hom ▷ f ≫ adj.counit) =
        e.hom ▷ 𝟙 a ≫ rightZigzag adj.unit adj.counit ≫ 𝟙 b ◁ e.inv := by
      simp only [rightZigzag, bicategoricalComp, BicategoricalCoherence.refl_iso,
        BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc'_iso,
        Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerRightIso_hom,
        id_whiskerRight, Category.id_comp, Category.assoc,
        comp_whiskerRight, whiskerLeft_comp]
      rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
        ← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
        whisker_exchange]
    rw [key, adj.right_triangle]
    simp only [Category.assoc, rightUnitor_naturality_assoc,
      leftUnitor_inv_naturality_assoc, ← whiskerLeft_comp,
      Iso.hom_inv_id, Category.comp_id]
    bicategory

/-- Transport along the identity isomorphism retains the original adjunction. -/
@[simp]
theorem ofIsoRight_refl (adj : f ⊣ g) :
    adj.ofIsoRight (Iso.refl g) = adj := by
  ext <;> simp

end CategoryTheory.Bicategory.Adjunction
