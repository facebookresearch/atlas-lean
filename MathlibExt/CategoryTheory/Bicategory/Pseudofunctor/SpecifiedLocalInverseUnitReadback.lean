/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.SpecifiedLocalInverseReflection

@[expose] public section

/-!
# Whole original unit-image readback of the specified inverse

The inverse unitor lift and original forward unitor compose to the
SAME actual local counit at the target identity one-cell. This retains
both inverse triangles and the original unit map for later coherence.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe uB vB wB uC vC wC

open CategoryTheory
open scoped Bicategory

namespace CategoryTheory.Pseudofunctor.SpecifiedLocalInverse

variable {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {F : B ⥤ᵖ C} (D : F.SpecifiedLocalInverse)

set_option backward.isDefEq.respectTransparency false in
/-- The SAME actual lifted inverse unitor reads back to its original local-counit word. -/
theorem mapId_counit (a : C) :
    (D.forward a a).map (D.mapId a).hom ≫ (D.forwardId a).hom = (D.mapIso (𝟙 a)).hom := by
  have h := D.mapId_hom_image a
  change (D.forward a a).map (D.mapId a).hom = (D.mapIdImage a).hom at h
  rw [h]
  dsimp only [mapIdImage, Iso.trans_hom, Iso.symm_hom, Iso.trans, Iso.symm]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end CategoryTheory.Pseudofunctor.SpecifiedLocalInverse
