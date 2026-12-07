/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ReflectedStrongTransNativeImages
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.UnitImageReadbacks

/-!
# The actual reflected strong-transformation unit equation

The SAME native unitor/compositor images and both inverse triangles
reduce the complete source unit equation to the actual image unit law.
The original faithful local Hom functor reflects it.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe uA vA wA uB vB wB uC vC wC

open CategoryTheory Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {F G : A ⥤ᵖ B} (Q : B ⥤ᵖ C)
  (hQ : ∀ a b, (Q.toPrelaxFunctor.mapFunctor a b).FullyFaithful)
  (τ : F.comp Q ⟶ G.comp Q)
  (c : ∀ a, F.obj a ⟶ G.obj a) (κ : ∀ a, Q.map (c a) ≅ τ.app a)

set_option backward.isDefEq.respectTransparency false in
/-- The complete reflected unit law is derived from the SAME native image unit and both whole unitor readbacks. -/
theorem reflectedNaturality_identity (a : A) :
    (reflectedNaturality Q hQ τ c κ (𝟙 a)).hom ≫ c a ◁ (G.mapId a).hom =
      (F.mapId a).hom ▷ c a ≫ (λ_ (c a)).hom ≫ (ρ_ (c a)).inv := by
  apply (hQ (F.obj a) (G.obj a)).map_injective
  change Q.map₂ _ = Q.map₂ _
  simp only [PrelaxFunctor.map₂_comp, Q.map₂_whisker_right, Q.map₂_whisker_left,
    Q.map₂_left_unitor, map2RightUnitorInv, nativeReflectionNaturality_image,
    rightUnitorImage, Iso.trans, whiskerLeftIso_inv,
    Category.assoc, Iso.inv_hom_id_assoc]
  rw [← cancel_mono (Q.mapComp (c a) (𝟙 (G.obj a))).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← cancel_mono (Q.map (c a) ◁ (Q.mapId (G.obj a)).hom)]
  simp only [Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id,
    Category.comp_id]
  simpa only [whiskerLeft_comp, comp_whiskerRight, Category.assoc] using
    congrArg (fun k => (Q.mapComp (F.map (𝟙 a)) (c a)).hom ≫ k)
      (nativeReflectionNaturality_identity Q τ c κ a)

end CategoryTheory.Pseudofunctor
