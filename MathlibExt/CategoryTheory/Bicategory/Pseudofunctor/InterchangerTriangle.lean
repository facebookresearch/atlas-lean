/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.InterchangerComposition

/-!
# Whole triangle comparisons respect the two-stage interchanger paste

An actual invertible modification from the composite to the direct
transformation commutes with the fixed interchanger. Its two images are
the entire right-whiskered modifications. The equality retains all
original one-cell naturalities through the existing whole operators.
-/
@[expose] public section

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
  {F₀ F₁ F₂ : A ⥤ᵖ B} {G H : B ⥤ᵖ C}
  (η : F₀ ⟶ F₁) (η' : F₁ ⟶ F₂) (ξ : F₀ ⟶ F₂)
  (θ : G ⟶ H) (μ : η ≫ η' ≅ ξ)

/-- Both full images of the given actual comparison commute with the same whole two-stage interchanger. -/
theorem interchanger_triangle :
    whiskerRightIso ((pfWhiskerRightFunctor (F₀) (F₂) (G)).mapIso μ) (pfWhiskerLeft F₂ θ) ≪≫
        interchanger ξ θ =
    interchangerCompositePaste η η' θ ≪≫
      whiskerLeftIso (pfWhiskerLeft F₀ θ) ((pfWhiskerRightFunctor (F₀) (F₂) (H)).mapIso μ) := by
  rw [← interchanger_comp]
  apply Iso.ext
  change (pfWhiskerRightMod G μ.hom ▷ pfWhiskerLeft F₂ θ) ≫
      (interchanger ξ θ).hom =
    (interchanger (η ≫ η') θ).hom ≫
      (pfWhiskerLeft F₀ θ ◁ pfWhiskerRightMod H μ.hom)
  exact interchanger_nat_left μ.hom θ

end CategoryTheory.Pseudofunctor
