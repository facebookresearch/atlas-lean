/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Interchange
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTransTransportComposition

/-!
# A whole native interchanger with both identity sides

The full source and target pseudofunctor records are identified before
the interchanger is transported. Genuine modifications identifying both
postcomposition sides with identities then compare the two entire
precomposed transformations, including both modification naturalities.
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
  {H K : A ⥤ᵖ B} {R₀ R₁ : B ⥤ᵖ C}
  (τ : H ⟶ K) (α : R₀ ⟶ R₁) (X Y : A ⥤ᵖ C)
  (hH₀ : X = H.comp R₀) (hH₁ : Y = H.comp R₁)
  (hK₀ : X = K.comp R₀) (hK₁ : Y = K.comp R₁)

/-- The first entire native side retains both proved original endpoint records. -/
def interchangerFirstSide : X ⟶ X :=
  StrongTrans.transportEndpoints hH₀ hK₀ (pfWhiskerRight τ R₀)

/-- The opposite entire side retains the SAME full original target records. -/
def interchangerSecondSide : Y ⟶ Y :=
  StrongTrans.transportEndpoints hH₁ hK₁ (pfWhiskerRight τ R₁)

/-- The first full endpoint word follows the SAME original transformation. -/
def interchangerFirstWord : X ⟶ Y :=
  StrongTrans.transportEndpoints hH₀ hH₁ (pfWhiskerLeft H α)

/-- The other full endpoint word follows the SAME original target map. -/
def interchangerSecondWord : X ⟶ Y :=
  StrongTrans.transportEndpoints hK₀ hK₁ (pfWhiskerLeft K α)

/-- Both actual identity side modifications cancel in the whole original interchanger. -/
def interchangerIdentitySides
    (i₀ : interchangerFirstSide τ X hH₀ hK₀ ≅ 𝟙 X)
    (i₁ : interchangerSecondSide τ Y hH₁ hK₁ ≅ 𝟙 Y) :
    interchangerFirstWord α X Y hH₀ hH₁ ≅
      interchangerSecondWord α X Y hK₀ hK₁ := by
  let s₀ := interchangerFirstSide τ X hH₀ hK₀
  let s₁ := interchangerSecondSide τ Y hH₁ hK₁
  let η := interchangerFirstWord α X Y hH₀ hH₁
  let θ := interchangerSecondWord α X Y hK₀ hK₁
  have hs : HEq (s₀ ≫ θ) (pfWhiskerRight τ R₀ ≫ pfWhiskerLeft K α) := by
    change HEq (StrongTrans.vcomp
      (StrongTrans.transportEndpoints hH₀ hK₀ (pfWhiskerRight τ R₀))
      (StrongTrans.transportEndpoints hK₀ hK₁ (pfWhiskerLeft K α))) _
    rw [StrongTrans.transportEndpoints_comp hH₀ hK₀ hK₁]
    exact (StrongTrans.transportEndpoints_heq _ _ _).symm
  have ht : HEq (η ≫ s₁) (pfWhiskerLeft H α ≫ pfWhiskerRight τ R₁) := by
    change HEq (StrongTrans.vcomp
      (StrongTrans.transportEndpoints hH₀ hH₁ (pfWhiskerLeft H α))
      (StrongTrans.transportEndpoints hH₁ hK₁ (pfWhiskerRight τ R₁))) _
    rw [StrongTrans.transportEndpoints_comp hH₀ hH₁ hK₁]
    exact (StrongTrans.transportEndpoints_heq _ _ _).symm
  let j : (s₀ ≫ θ) ≅ (η ≫ s₁) :=
    StrongTrans.transportIsoEndpoints hH₀ hK₁ hs ht (interchanger τ α)
  exact (ρ_ η).symm ≪≫ whiskerLeftIso η i₁.symm ≪≫ j.symm ≪≫
    whiskerRightIso i₀ θ ≪≫ λ_ θ

end CategoryTheory.Pseudofunctor
