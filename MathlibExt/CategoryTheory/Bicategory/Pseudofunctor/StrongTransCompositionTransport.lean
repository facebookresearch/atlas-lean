/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTransEndpointTransport

/-!
# Full strong-transformation composition under proved endpoint equations

Two consecutive endpoint transports and composition retain exactly the
same original whole transformations and all their naturality data.
The laws are ordinary equality transport, with independent bicategory
object, one-cell and two-cell universes.
-/
@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe uA vA wA uB vB wB

open CategoryTheory Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {A : Type uA} [Bicategory.{wA, vA} A] {B : Type uB} [Bicategory.{wB, vB} B]

/-- The complete original transformation composite retains its same transported components and full naturality. -/
theorem transportEndpoints_comp {F₀ F₁ G₀ G₁ H₀ H₁ : A ⥤ᵖ B}
    (hF : F₀ = F₁) (hG : G₀ = G₁) (hH : H₀ = H₁) (η : F₁ ⟶ G₁) (θ : G₁ ⟶ H₁) :
    vcomp (transportEndpoints hF hG η) (transportEndpoints hG hH θ) =
      transportEndpoints hF hH (vcomp η θ) := by
  cases hF
  cases hG
  cases hH
  rfl

end CategoryTheory.Pseudofunctor.StrongTrans
