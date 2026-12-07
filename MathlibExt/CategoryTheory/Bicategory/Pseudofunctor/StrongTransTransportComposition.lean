/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EndpointTransport
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTransCompositionTransport
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Transport

/-!
# Whole composition after complete strong-transformation endpoint transport

The canonical composition transport is reused. The same endpoint transport
also reads the hom of an existing rebased equivalence without altering its choices.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe uA vA wA uB vB wB

open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]

/-- The hom of the same rebased whole equivalence is its complete endpoint transport. -/
theorem rebase_hom_eq_transport
    {F₀ F₁ G₀ G₁ : A ⥤ᵖ B} (hF : F₀ = F₁) (hG : G₀ = G₁)
    (e : Bicategory.Equivalence F₁ G₁) :
    (Bicategory.Equivalence.rebase hF hG e).hom = transportEndpoints hF hG e.hom :=
  eq_of_heq ((Bicategory.Equivalence.rebase_hom hF hG e).trans
    (transportEndpoints_heq hF hG e.hom))

end CategoryTheory.Pseudofunctor.StrongTrans
