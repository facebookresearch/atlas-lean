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

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EqualityTransport.Isos
public import MathlibExt.CategoryTheory.IsEqualityMorphism.Transport
public import MathlibExt.CategoryTheory.IsEqualityMorphism
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-! # The actual chosen mate of full equality-transport cells and caps -/

@[expose] public section

noncomputable section

namespace CategoryTheory

open Category Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe u v w

/-- The actual chosen conjugation uses its given unit and counit as full equality morphisms. -/
theorem isEqualityMorphism_conjugate {B : Type u} [Bicategory.{w, v} B]
    [Bicategory.Strict B] {a b : B} {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a}
    (A : l₁ ⊣ r₁) (U : l₂ ⊣ r₂) {α : l₂ ⟶ l₁}
    (hUnit : IsEqualityMorphism U.unit) (hCounit : IsEqualityMorphism A.counit)
    (hα : IsEqualityMorphism α) : IsEqualityMorphism (conjugateEquiv A U α) := by
  rw [conjugateEquiv_apply']
  exact isEqualityMorphism_comp
    (isEqualityMorphism_inv (isEqualityTransport_rightUnitor r₁))
    (isEqualityMorphism_comp (isEqualityMorphism_whiskerLeft r₁ hUnit)
      (isEqualityMorphism_comp
        (isEqualityMorphism_whiskerLeft r₁ (isEqualityMorphism_whiskerRight hα r₂))
        (isEqualityMorphism_comp
          (isEqualityMorphism_inv (isEqualityTransport_associator r₁ l₁ r₂))
          (isEqualityMorphism_comp (isEqualityMorphism_whiskerRight hCounit r₂)
            (isEqualityMorphism_hom (isEqualityTransport_leftUnitor r₂))))))

/-- Both directions of the actual chosen mate Iso retain the original equality caps. -/
theorem isEqualityTransport_conjugateIso {B : Type u} [Bicategory.{w, v} B]
    [Bicategory.Strict B] {a b : B} {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a}
    (A : l₁ ⊣ r₁) (U : l₂ ⊣ r₂) {E : l₂ ≅ l₁}
    (hUnit : IsEqualityMorphism U.unit) (hCounit : IsEqualityMorphism A.counit)
    (hE : IsEqualityTransport E) : IsEqualityTransport (conjugateIsoEquiv A U E) :=
  isEqualityTransport_of_hom
    (isEqualityMorphism_conjugate A U hUnit hCounit (isEqualityMorphism_hom hE))

end CategoryTheory
