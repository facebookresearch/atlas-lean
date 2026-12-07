/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.InterchangerEndpointTransport

/-!
# Original source pseudofunctor equations retain the complete interchanger

These reversible transports change only proved source pseudofunctor
or transformation equalities. Both whole modifications and all their
original naturality fields remain the same supplied data.
-/
@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe uA vA wA uB vB wB uC vC wC

open CategoryTheory Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.InterchangerSourceTransport

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {F₀ F₁ G₀ G₁ : A ⥤ᵖ B} {R S : B ⥤ᵖ C}
  (hF : F₀ = F₁) (hG : G₀ = G₁) (η : F₁ ⟶ G₁) (θ : R ⟶ S)

/-- Recover the same whole horizontal-order comparison at the original source endpoints. -/
def transport (e : hcomp η θ ≅ hcomp' η θ) :
    hcomp (StrongTrans.transportEndpoints hF hG η) θ ≅ hcomp' (StrongTrans.transportEndpoints hF hG η) θ := by
  cases hF
  cases hG
  exact e

/-- Both directions of the transported whole Iso retain their original value. -/
theorem transport_heq (e : hcomp η θ ≅ hcomp' η θ) :
    HEq (transport hF hG η θ e) e := by
  cases hF
  cases hG
  rfl

/-- The original interchanger is unchanged by those source endpoint equations. -/
theorem transport_interchanger : transport hF hG η θ (interchanger η θ) =
    interchanger (StrongTrans.transportEndpoints hF hG η) θ := by
  cases hF
  cases hG
  rfl

/-- A proved full source-value equality retypes the complete horizontal comparison. -/
def changeSource {F G : A ⥤ᵖ B} {η₀ η₁ : F ⟶ G} (h : η₀ = η₁)
    (θ : R ⟶ S) (e : hcomp η₁ θ ≅ hcomp' η₁ θ) : hcomp η₀ θ ≅ hcomp' η₀ θ := by
  cases h
  exact e

/-- The same full source-value equality retains the exact original interchanger. -/
theorem changeSource_interchanger {F G : A ⥤ᵖ B} {η₀ η₁ : F ⟶ G} (h : η₀ = η₁)
    (θ : R ⟶ S) : changeSource h θ (interchanger η₁ θ) = interchanger η₀ θ := by
  cases h
  rfl

end CategoryTheory.Pseudofunctor.InterchangerSourceTransport
