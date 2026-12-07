/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTransCompositionTransport

/-!
# Whole endpoint transports at explicit component equations

These generic component equations read the already constructed whole
transports. They change only proved endpoint types and preserve the
original modification and naturality fields. No independently chosen
component family is promoted to a modification.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe uA vA wA uB vB wB

open CategoryTheory Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]

/-- A constructed whole modification retype retains its complete forward component. -/
theorem transportIsoEndpoints_hom_app_heq {F₀ F₁ G₀ G₁ : A ⥤ᵖ B} (hF : F₀ = F₁) (hG : G₀ = G₁)
    {η θ : F₁ ⟶ G₁} (e : η ≅ θ) (a : A) :
    HEq (((transportIsoEndpoints (hF) (hG)
      (transportEndpoints_heq (hF) (hG) _).symm
      (transportEndpoints_heq (hF) (hG) _).symm (e))).hom.as.app a) (e.hom.as.app a) := by
  cases hF
  cases hG
  rfl

/-- The equality-induced whole Iso has its actual identity component after the given endpoint
transport. -/
theorem transportEqIso_hom_app_heq {F₀ F₁ G₀ G₁ : A ⥤ᵖ B}
    (hF : F₀ = F₁) (hG : G₀ = G₁) (η : F₁ ⟶ G₁) (θ : F₀ ⟶ G₀)
    (h : HEq η θ) (a : A) :
    HEq
      (((eqToIso (eq_of_heq
        ((transportEndpoints_heq (hF) (hG) (η)).symm.trans (h))))).hom.as.app a)
      (𝟙 (θ.app a))
      := by
  cases hF
  cases hG
  have he : η = θ := eq_of_heq h
  cases he
  rfl

/-- The inverse component of that same whole equality Iso is the retained identity. -/
theorem transportEqIso_inv_app_heq {F₀ F₁ G₀ G₁ : A ⥤ᵖ B}
    (hF : F₀ = F₁) (hG : G₀ = G₁) (η : F₁ ⟶ G₁) (θ : F₀ ⟶ G₀)
    (h : HEq η θ) (a : A) :
    HEq
      (((eqToIso (eq_of_heq
        ((transportEndpoints_heq (hF) (hG) (η)).symm.trans (h))))).inv.as.app a)
      (𝟙 (θ.app a))
      := by
  cases hF
  cases hG
  have he : η = θ := eq_of_heq h
  cases he
  rfl

end CategoryTheory.Pseudofunctor.StrongTrans
