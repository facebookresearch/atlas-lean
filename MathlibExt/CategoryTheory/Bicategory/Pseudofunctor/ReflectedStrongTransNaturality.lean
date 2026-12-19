/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ReflectedStrongTransNativeImages

/-!
# Arbitrary two-cell naturality of the actual reflected comparison

The full original compositor image formulas and their inverse triangles
reduce the equation to the SAME actual image transformation's naturality.
Faithfulness of the original native Hom functor reflects that equation.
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
/-- Every originally supplied noninvertible two-cell obeys the genuine reflected naturality equation. -/
theorem reflectedNaturality_twoCell {a b : A} {f g : a ⟶ b} (η : f ⟶ g) :
    F.map₂ η ▷ c b ≫ (reflectedNaturality Q hQ τ c κ g).hom =
      (reflectedNaturality Q hQ τ c κ f).hom ≫ c a ◁ G.map₂ η := by
  apply (hQ (F.obj a) (G.obj b)).map_injective
  change Q.map₂ _ = Q.map₂ _
  simp only [PrelaxFunctor.map₂_comp, Q.map₂_whisker_right, Q.map₂_whisker_left,
    nativeReflectionNaturality_image, Category.assoc, Iso.inv_hom_id_assoc]
  simpa only [Category.assoc] using congrArg
    (fun k => (Q.mapComp (F.map f) (c b)).hom ≫ k ≫ (Q.mapComp (c a) (G.map g)).inv)
      (nativeReflectionNaturality_twoCell Q τ c κ η)

end CategoryTheory.Pseudofunctor
