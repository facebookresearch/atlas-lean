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

public import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# Compositor unit comparisons in a bicategory

The given compositor and the two component Isos satisfy this unitor and
interchange calculation in any bicategory. The original theorem name,
selected Isos, triangle helper and proof are retained.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor

open Category Bicategory

universe wB vB uB

variable {B : Type uB} [Bicategory.{wB, vB} B]

/-- The inverse triangle word, obtained from the actual bicategory triangle. -/
@[reassoc] private theorem copyHom_triangle_inv
    {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (α_ f (𝟙 b) g).inv ≫ (ρ_ f).hom ▷ g = f ◁ (λ_ g).hom := by
  rw [Iso.inv_comp_eq]
  exact (Bicategory.triangle f g).symm

/-- Native unitor/interchange calculation for the copied compositor. -/
theorem copyHom_compositor_unit_word
    {a b c : B} {u v : a ⟶ b} {s t : b ⟶ c} {q : a ⟶ c}
    (su : v ≅ u) (st : t ≅ s) (K : q ≅ u ≫ s) :
    (K.hom ▷ 𝟙 c) ≫ (α_ u s (𝟙 c)).hom ≫
        u ◁ ((ρ_ s).hom ≫ st.inv ≫ (λ_ t).inv) ≫
        (α_ u (𝟙 b) t).inv ≫
        ((ρ_ u).hom ≫ su.inv ≫ (λ_ v).inv) ▷ t ≫
        (α_ (𝟙 a) v t).hom =
      (ρ_ q).hom ≫ K.hom ≫ (su.inv ▷ s) ≫
        (v ◁ st.inv) ≫ (λ_ (v ≫ t)).inv := by
  simp only [Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight,
    Category.assoc]
  rw [Bicategory.whiskerLeft_rightUnitor]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [Bicategory.rightUnitor_naturality_assoc]
  rw [Bicategory.leftUnitor_inv_whiskerRight]
  simp only [Category.assoc]
  rw [copyHom_triangle_inv_assoc]
  simp only [← Bicategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
    Bicategory.whiskerLeft_id, Category.id_comp]
  rw [Bicategory.whisker_exchange_assoc]
  simp only [Category.comp_id]

end CategoryTheory.Pseudofunctor
