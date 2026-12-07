/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EqualityTransport.MorphismMates

/-! # Inverse conjugation retains the actual chosen equality cells and adjunction caps -/

noncomputable section

namespace CategoryTheory

open Category Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe u v w

/-- Inverse conjugation uses the full original first unit and second counit. -/
theorem isEqualityMorphism_conjugateInv {B : Type u} [Bicategory.{w, v} B]
    [Bicategory.Strict B] {a b : B} {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a}
    (A : l₁ ⊣ r₁) (U : l₂ ⊣ r₂) {α : r₁ ⟶ r₂}
    (hUnit : IsEqualityMorphism A.unit) (hCounit : IsEqualityMorphism U.counit)
    (hα : IsEqualityMorphism α) : IsEqualityMorphism ((conjugateEquiv A U).symm α) := by
  rw [conjugateEquiv_symm_apply']
  exact isEqualityMorphism_comp
    (isEqualityMorphism_inv (isEqualityTransport_leftUnitor l₂))
    (isEqualityMorphism_comp (isEqualityMorphism_whiskerRight hUnit l₂)
      (isEqualityMorphism_comp
        (isEqualityMorphism_hom (isEqualityTransport_associator l₁ r₁ l₂))
        (isEqualityMorphism_comp
          (isEqualityMorphism_whiskerLeft l₁ (isEqualityMorphism_whiskerRight hα l₂))
          (isEqualityMorphism_comp (isEqualityMorphism_whiskerLeft l₁ hCounit)
            (isEqualityMorphism_hom (isEqualityTransport_rightUnitor l₁))))))

/-- The whole inverse-conjugated Iso retains both actual chosen directions and caps. -/
theorem isEqualityTransport_conjugateIsoInv {B : Type u} [Bicategory.{w, v} B]
    [Bicategory.Strict B] {a b : B} {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a}
    (A : l₁ ⊣ r₁) (U : l₂ ⊣ r₂) {E : r₁ ≅ r₂}
    (hUnit : IsEqualityMorphism A.unit) (hCounit : IsEqualityMorphism U.counit)
    (hE : IsEqualityTransport E) : IsEqualityTransport ((conjugateIsoEquiv A U).symm E) :=
  isEqualityTransport_of_hom
    (isEqualityMorphism_conjugateInv A U hUnit hCounit (isEqualityMorphism_hom hE))

end CategoryTheory
