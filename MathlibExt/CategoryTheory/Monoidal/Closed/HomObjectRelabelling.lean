/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment

/-!
# Literal internal-Hom operations under an isomorphism of objects

Only actual object isomorphisms are used. The existing enriched
whiskering and cancellation theorems prove the full three-object
composition formula, including cancellation of the middle isomorphism.
-/

noncomputable section
universe u v
open CategoryTheory Category MonoidalCategory MonoidalClosed
open scoped MonoidalCategory MonoidalClosed

namespace CategoryTheory.MonoidalClosed
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C]

/-- Changing both ends by the SAME object isomorphism preserves the entire closed identity. -/
@[reassoc] theorem identity_isoConjugate {A A' : C} (hA : A ≅ A') :
    MonoidalClosed.id A ≫ (pre hA.inv).app A ≫ (ihom A').map hA.hom = MonoidalClosed.id A' := by
  rw [MonoidalClosed.id_eq, curry_pre_app_assoc, ← curry_natural_right, MonoidalClosed.id_eq]
  apply congrArg curry
  rw [rightUnitor_naturality, Category.assoc, hA.inv_hom_id, Category.comp_id]

/-- Original composition retains the two endpoint changes and cancels the actual middle object isomorphism. -/
@[reassoc] theorem composition_isoConjugate {A A' B B' X X' : C}
    (hA : A ≅ A') (hB : B ≅ B') (hX : X ≅ X') :
    MonoidalClosed.comp A B X ≫ (pre hA.inv).app X ≫ (ihom A').map hX.hom =
      (((pre hA.inv).app B ≫ (ihom A').map hB.hom) ⊗ₘ
        ((pre hB.inv).app X ≫ (ihom B').map hX.hom)) ≫ MonoidalClosed.comp A' B' X' := by
  have hs := eComp_eHomWhiskerRight C hA.inv B X
  have ht := eComp_eHomWhiskerLeft C A' B' hX.hom
  have hm := eHom_whisker_cancel (X := A') (Z := X) C hB
  simp only [enrichedCategorySelf_comp, enrichedCategorySelf_hom, enrichedOrdinaryCategorySelf_eHomWhiskerRight,
    enrichedOrdinaryCategorySelf_eHomWhiskerLeft] at hs ht hm
  rw [← Category.assoc, hs, Category.assoc]
  conv_rhs =>
    rw [tensorHom_def, comp_whiskerRight, whiskerLeft_comp]
    simp only [Category.assoc]
    rw [← ht]
  slice_rhs 2 4 => exact hm

end CategoryTheory.MonoidalClosed
