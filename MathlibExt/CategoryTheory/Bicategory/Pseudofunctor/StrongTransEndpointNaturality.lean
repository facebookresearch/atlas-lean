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
# Naturality readback after complete strong-transformation endpoint transport

The complete pseudofunctor endpoints are identified before any naturality
field is projected. The original naturality Iso and both of its actual
two-cell directions are retained under this same transport.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
universe uB vB wB uC vC wC

open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {F₀ F₁ G₀ G₁ : B ⥤ᵖ C} (hF : F₀ = F₁) (hG : G₀ = G₁)
  (η : F₁ ⟶ G₁) {a b : B} (f : a ⟶ b)

/-- The whole original naturality Iso is retained after endpoint transport. -/
theorem transportEndpoints_naturality_heq :
    HEq ((transportEndpoints hF hG η).naturality f) (η.naturality f) := by
  cases hF
  cases hG
  rfl

/-- The same original forward naturality two-cell is retained. -/
theorem transportEndpoints_naturality_hom_heq :
    HEq ((transportEndpoints hF hG η).naturality f).hom (η.naturality f).hom := by
  cases hF
  cases hG
  rfl

/-- The same original inverse naturality two-cell is retained. -/
theorem transportEndpoints_naturality_inv_heq :
    HEq ((transportEndpoints hF hG η).naturality f).inv (η.naturality f).inv := by
  cases hF
  cases hG
  rfl

end CategoryTheory.Pseudofunctor.StrongTrans
