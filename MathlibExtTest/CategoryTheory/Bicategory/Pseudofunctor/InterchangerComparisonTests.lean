/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.InterchangerComparison
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.InterchangerCompositeComparison
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.InterchangerRectanglePasting
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.InterchangerSourceComparison

/-! # Typed clients of whole pseudofunctor interchanger comparisons -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe uA vA wA uB vB wB uC vC wC

open CategoryTheory Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {F₀ F₁ F₂ : A ⥤ᵖ B} {R S T : B ⥤ᵖ C}

section Horizontal
variable (η : F₀ ⟶ F₂) (θ : R ⟶ S)

example :
    (pfWhiskerRight η R ≫ pfWhiskerLeft F₂ θ) ≅
      (pfWhiskerLeft F₀ θ ≫ pfWhiskerRight η S) :=
  interchanger η θ

example (a : A) : (interchanger η θ).hom.as.app a = (θ.naturality (η.app a)).hom :=
  interchanger_hom_app η θ a

example (a : A) : (interchanger η θ).inv.as.app a = (θ.naturality (η.app a)).inv :=
  interchanger_inv_app η θ a

example {η' : F₀ ⟶ F₂} {θ' : R ⟶ S} (Γ : η ⟶ η') (Δ : θ ⟶ θ') :
    hcompMod Γ Δ ≫ (interchanger η' θ').hom = (interchanger η θ).hom ≫ hcompMod' Γ Δ :=
  interchanger_naturality Γ Δ

example (θ' : S ⟶ T) :
    interchanger η (θ ≫ θ') = interchangerCompositeRightPaste η θ θ' :=
  interchanger_comp_right η θ θ'

end Horizontal

section Single
open InterchangerComparison

variable {η ξ : F₀ ⟶ F₂} (θ : R ⟶ S) (μ : η ≅ ξ)

example : firstImage (ofIso θ μ) = (pfWhiskerRightFunctor F₀ F₂ R).mapIso μ := rfl

example : secondImage (ofIso θ μ) = (pfWhiskerRightFunctor F₀ F₂ S).mapIso μ := rfl

example :
    whiskerRightIso ((pfWhiskerRightFunctor F₀ F₂ R).mapIso μ) (pfWhiskerLeft F₂ θ) ≪≫
        interchanger ξ θ =
      interchanger η θ ≪≫
        whiskerLeftIso (pfWhiskerLeft F₀ θ) ((pfWhiskerRightFunctor F₀ F₂ S).mapIso μ) :=
  (realize (ofIso θ μ)).pasting

example :
    (whiskerRightIso ((pfWhiskerRightFunctor F₀ F₂ R).mapIso μ) (pfWhiskerLeft F₂ θ)).symm ≪≫
        interchanger η θ ≪≫
        whiskerLeftIso (pfWhiskerLeft F₀ θ) ((pfWhiskerRightFunctor F₀ F₂ S).mapIso μ) =
      interchanger ξ θ :=
  InterchangerSourceComparison.whole μ θ

end Single

section Composite
open InterchangerCompositeComparison

variable (η : F₀ ⟶ F₁) (η' : F₁ ⟶ F₂) (ξ : F₀ ⟶ F₂) (θ : R ⟶ S)
  (μ : η ≫ η' ≅ ξ)

example : firstImage (ofIso η η' ξ θ μ) = (pfWhiskerRightFunctor F₀ F₂ R).mapIso μ := rfl

example : secondImage (ofIso η η' ξ θ μ) = (pfWhiskerRightFunctor F₀ F₂ S).mapIso μ := rfl

example : paste (ofIso η η' ξ θ μ) = interchangerCompositePaste η η' θ := rfl

example : interchanger (η ≫ η') θ = interchangerCompositePaste η η' θ :=
  interchanger_comp η η' θ

example :
    whiskerRightIso ((pfWhiskerRightFunctor F₀ F₂ R).mapIso μ) (pfWhiskerLeft F₂ θ) ≪≫
        interchanger ξ θ =
      interchangerCompositePaste η η' θ ≪≫
        whiskerLeftIso (pfWhiskerLeft F₀ θ) ((pfWhiskerRightFunctor F₀ F₂ S).mapIso μ) :=
  (realize (ofIso η η' ξ θ μ)).pasting

end Composite

section Rectangle
variable {G₀ G₁ : A ⥤ᵖ B} {x : F₀ ⟶ G₀} {b : G₀ ⟶ G₁} {a : F₀ ⟶ F₁} {y : F₁ ⟶ G₁}
  (s : x ≫ b ≅ a ≫ y) (θ : R ⟶ S)

example : interchangerRectangleProjection R s =
    (pfWhiskerRightVcomp x b R).symm ≪≫ pfWhiskerRightIso R s ≪≫ pfWhiskerRightVcomp a y R := rfl

example :
    whiskerRightIso (interchangerRectangleProjection R s) (pfWhiskerLeft G₁ θ) ≪≫
        interchangerRectangleLeg a y θ =
      interchangerRectangleLeg x b θ ≪≫
        whiskerLeftIso (pfWhiskerLeft F₀ θ) (interchangerRectangleProjection S s) :=
  interchanger_rectangle s θ

end Rectangle

end CategoryTheory.Pseudofunctor
