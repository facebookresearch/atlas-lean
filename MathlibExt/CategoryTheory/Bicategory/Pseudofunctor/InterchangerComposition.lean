/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Interchange

/-!
# Whole interchanger pasting for two original strong transformations

The actual naturality-composition law of the fixed strong transformation
determines the two-stage whole modification paste. All source object,
one-cell and two-cell universes are independent.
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
  (η : F₀ ⟶ F₁) (η' : F₁ ⟶ F₂) (θ : G ⟶ H)

/-- Paste the two actual whole interchangers with the original right-whiskering compositors. -/
def interchangerCompositePaste : hcomp (η ≫ η') θ ≅ hcomp' (η ≫ η') θ :=
  whiskerRightIso (pfWhiskerRightVcomp η η' G) (pfWhiskerLeft F₂ θ) ≪≫
    α_ (pfWhiskerRight η G) (pfWhiskerRight η' G) (pfWhiskerLeft F₂ θ) ≪≫
    whiskerLeftIso (pfWhiskerRight η G) (interchanger η' θ) ≪≫
    (α_ (pfWhiskerRight η G) (pfWhiskerLeft F₁ θ) (pfWhiskerRight η' H)).symm ≪≫
    whiskerRightIso (interchanger η θ) (pfWhiskerRight η' H) ≪≫
    α_ (pfWhiskerLeft F₀ θ) (pfWhiskerRight η H) (pfWhiskerRight η' H) ≪≫
    whiskerLeftIso (pfWhiskerLeft F₀ θ) (pfWhiskerRightVcomp η η' H).symm

/-- The whole pasted modification is exactly the interchanger on the same literal composite. -/
theorem interchanger_comp : interchanger (η ≫ η') θ = interchangerCompositePaste η η' θ := by
  apply Iso.ext
  ext a
  change (θ.naturality (η.app a ≫ η'.app a)).hom =
    (G.mapComp (η.app a) (η'.app a)).hom ▷ θ.app (F₂.obj a) ≫
      (α_ (G.map (η.app a)) (G.map (η'.app a)) (θ.app (F₂.obj a))).hom ≫
      G.map (η.app a) ◁ (θ.naturality (η'.app a)).hom ≫
      (α_ (G.map (η.app a)) (θ.app (F₁.obj a)) (H.map (η'.app a))).inv ≫
      (θ.naturality (η.app a)).hom ▷ H.map (η'.app a) ≫
      (α_ (θ.app (F₀.obj a)) (H.map (η.app a)) (H.map (η'.app a))).hom ≫
      θ.app (F₀.obj a) ◁ (H.mapComp (η.app a) (η'.app a)).inv
  exact θ.naturality_comp_hom (η.app a) (η'.app a)

variable {P P' : A ⥤ᵖ B} {K L M : B ⥤ᵖ C}
  (κ : P ⟶ P') (τ : K ⟶ L) (τ' : L ⟶ M)

/-- Paste both actual interchangers across the complete second-slot vertical composite. -/
def interchangerCompositeRightPaste : hcomp κ (τ ≫ τ') ≅ hcomp' κ (τ ≫ τ') :=
  (α_ (pfWhiskerRight κ K) (pfWhiskerLeft P' τ) (pfWhiskerLeft P' τ')).symm ≪≫
    whiskerRightIso (interchanger κ τ) (pfWhiskerLeft P' τ') ≪≫
    (α_ (pfWhiskerLeft P τ) (pfWhiskerRight κ L) (pfWhiskerLeft P' τ')) ≪≫
    whiskerLeftIso (pfWhiskerLeft P τ) (interchanger κ τ') ≪≫
    (α_ (pfWhiskerLeft P τ) (pfWhiskerLeft P τ') (pfWhiskerRight κ M)).symm

/-- The complete right-slot paste is the original interchanger on that same composite. -/
theorem interchanger_comp_right :
    interchanger κ (τ ≫ τ') = interchangerCompositeRightPaste κ τ τ' := by
  apply Iso.ext
  apply StrongTrans.homCategory.ext
  intro a
  rfl

end CategoryTheory.Pseudofunctor
