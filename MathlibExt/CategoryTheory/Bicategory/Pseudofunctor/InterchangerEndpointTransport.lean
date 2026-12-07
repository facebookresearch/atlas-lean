/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Interchange
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTransEndpointTransport

/-!
# Whole interchanger transport at equal endpoint pseudofunctors

Only the proved endpoint pseudofunctor equations are eliminated.
The existing complete Iso, both modifications and every original
source one-cell naturality are retained.
-/
@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe uA vA wA uB vB wB uC vC wC

open CategoryTheory Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.InterchangerEndpointTransport

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {F G : A ⥤ᵖ B} {R₀ R₁ S₀ S₁ : B ⥤ᵖ C}
  (hR : R₀ = R₁) (hS : S₀ = S₁) (η : F ⟶ G) (θ : R₁ ⟶ S₁)

/-- Retype the same complete horizontal-order comparison at the proved original endpoints. -/
def transport (e : hcomp η θ ≅ hcomp' η θ) :
    hcomp η (StrongTrans.transportEndpoints hR hS θ) ≅ hcomp' η (StrongTrans.transportEndpoints hR hS θ) := by
  cases hR
  cases hS
  exact e

/-- The transported whole Iso retains its actual original value. -/
theorem transport_heq (e : hcomp η θ ≅ hcomp' η θ) :
    HEq (transport hR hS η θ e) e := by
  cases hR
  cases hS
  rfl

/-- Transporting the actual interchanger gives the exact interchanger of its transported endpoint. -/
theorem transport_interchanger : transport hR hS η θ (interchanger η θ) =
    interchanger η (StrongTrans.transportEndpoints hR hS θ) := by
  cases hR
  cases hS
  rfl

/-- A proved whole endpoint-value equality retypes the existing horizontal-order Iso. -/
def changeEndpoint {R S : B ⥤ᵖ C} {θ₀ θ₁ : R ⟶ S} (h : θ₀ = θ₁)
    (η : F ⟶ G) (e : hcomp η θ₁ ≅ hcomp' η θ₁) : hcomp η θ₀ ≅ hcomp' η θ₀ := by
  cases h
  exact e

/-- The same whole endpoint-value equality retains the exact original interchanger. -/
theorem changeEndpoint_interchanger {R S : B ⥤ᵖ C} {θ₀ θ₁ : R ⟶ S} (h : θ₀ = θ₁)
    (η : F ⟶ G) : changeEndpoint h η (interchanger η θ₁) = interchanger η θ₀ := by
  cases h
  rfl

end CategoryTheory.Pseudofunctor.InterchangerEndpointTransport
