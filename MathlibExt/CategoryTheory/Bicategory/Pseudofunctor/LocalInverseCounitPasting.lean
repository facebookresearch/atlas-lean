/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.CategoryTheory.Bicategory.Basic

@[expose] public section

/-!
# Complete local inverse counit pastings

The inverse compositor image is a whole composition of actual local
counits and the forward compositor inverse. Appending the forward
compositor and the two counits cancels by their SAME inverse triangles.
This pure native bicategory lemma supplies the explicit reflection word.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u v w

open CategoryTheory
open scoped Bicategory

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B}
  {f f' : a ⟶ b} {g g' : b ⟶ c} {h k : a ⟶ c}

/-- The complete local inverse image word retains and cancels both actual counits and compositor triangles. -/
theorem localInverseCounitPasting (κ : h ≅ f ≫ g) (κf : f' ≅ f) (κg : g' ≅ g)
    (P : k ≅ f' ≫ g') :
    (κ.hom ≫ f ◁ κg.inv ≫ κf.inv ▷ g' ≫ P.inv) ≫ P.hom ≫
      κf.hom ▷ g' ≫ f ◁ κg.hom = κ.hom := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hf : κf.inv ▷ g' ≫ κf.hom ▷ g' = 𝟙 _ := by
    rw [← comp_whiskerRight, κf.inv_hom_id, id_whiskerRight]
  have hg : f ◁ κg.inv ≫ f ◁ κg.hom = 𝟙 _ := by
    rw [← whiskerLeft_comp, κg.inv_hom_id, whiskerLeft_id]
  rw [← Category.assoc (κf.inv ▷ g') (κf.hom ▷ g') _, hf, Category.id_comp]
  exact (congrArg (fun t => κ.hom ≫ t) hg).trans (Category.comp_id _)

end CategoryTheory.Bicategory
