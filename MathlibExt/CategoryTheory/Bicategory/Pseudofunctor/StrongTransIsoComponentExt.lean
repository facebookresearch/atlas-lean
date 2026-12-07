/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EndpointTransport

/-!
# Full modification Iso extensionality at exact endpoint records

The complete original pseudofunctors and both transformation endpoint
records are identified before comparing Iso components. Equality of
every hom component then retains the whole Iso, its inverse and all
native modification naturality.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public section

noncomputable section
universe uA vA wA uB vB wB

open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]

/-- Every actual hom component determines the SAME full original Iso after all four endpoint records agree. -/
theorem iso_heq_of_component_heq
    {F₀ F₁ G₀ G₁ : A ⥤ᵖ B} (hF : F₀ = F₁) (hG : G₀ = G₁)
    {η₀ θ₀ : F₀ ⟶ G₀} {η₁ θ₁ : F₁ ⟶ G₁}
    (hη : HEq η₀ η₁) (hθ : HEq θ₀ θ₁) (i₀ : η₀ ≅ θ₀) (i₁ : η₁ ≅ θ₁)
    (hi : ∀ a : A, HEq (i₀.hom.as.app a) (i₁.hom.as.app a)) : HEq i₀ i₁ := by
  cases hF
  cases hG
  have hη' : η₀ = η₁ := eq_of_heq hη
  have hθ' : θ₀ = θ₁ := eq_of_heq hθ
  cases hη'
  cases hθ'
  apply heq_of_eq
  apply Iso.ext
  apply homCategory.ext
  intro a
  exact eq_of_heq (hi a)

end CategoryTheory.Pseudofunctor.StrongTrans
