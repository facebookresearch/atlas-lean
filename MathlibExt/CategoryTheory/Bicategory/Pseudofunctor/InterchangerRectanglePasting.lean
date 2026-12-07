/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.InterchangerComposition
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Whiskering

/-! # The two interchanger pastes of a full rectangle -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe uA vA wA uB vB wB uC vC wC uJ vJ wJ

open CategoryTheory Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor

attribute [local instance] StrongTrans.homCategory

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B] {C : Type uC} [Bicategory.{wC, vC} C]

private theorem removeCaps {J : Type uJ} [Category.{vJ} J]
    {a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ : J}
    (a : a₀ ≅ a₁) (b : b₀ ≅ b₁) (c : c₀ ≅ c₁) (d : d₀ ≅ d₁)
    (p : a₀ ≅ b₀) (q : c₀ ≅ d₀) (e : a₁ ≅ c₁) (f : b₁ ≅ d₁)
    (h : p ≪≫ b ≪≫ f ≪≫ d.symm = a ≪≫ e ≪≫ c.symm ≪≫ q) :
    a.symm ≪≫ p ≪≫ b ≪≫ f = e ≪≫ c.symm ≪≫ q ≪≫ d := by
  have hh := congrArg (fun i => a.symm ≪≫ i ≪≫ d) h
  simpa only [Iso.trans_assoc, Iso.symm_self_id_assoc, Iso.symm_self_id, Iso.trans_refl,
    Iso.refl_trans] using hh

private theorem right_trans {X : Type uJ} [Bicategory.{wJ, vJ} X]
    {a b c : X} {p q r : a ⟶ b} (i : p ≅ q) (j : q ≅ r) (k : b ⟶ c) :
    whiskerRightIso (i ≪≫ j) k = whiskerRightIso i k ≪≫ whiskerRightIso j k := by
  apply Iso.ext
  simp only [whiskerRightIso_hom, Iso.trans_hom, comp_whiskerRight]

private theorem left_trans {X : Type uJ} [Bicategory.{wJ, vJ} X]
    {a b c : X} (k : a ⟶ b) {p q r : b ⟶ c} (i : p ≅ q) (j : q ≅ r) :
    whiskerLeftIso k (i ≪≫ j) = whiskerLeftIso k i ≪≫ whiskerLeftIso k j := by
  apply Iso.ext
  simp only [whiskerLeftIso_hom, Iso.trans_hom, whiskerLeft_comp]

private theorem right_symm {X : Type uJ} [Bicategory.{wJ, vJ} X]
    {a b c : X} {p q : a ⟶ b} (i : p ≅ q) (k : b ⟶ c) :
    whiskerRightIso i.symm k = (whiskerRightIso i k).symm := by
  apply Iso.ext
  rfl

private theorem left_symm {X : Type uJ} [Bicategory.{wJ, vJ} X]
    {a b c : X} (k : a ⟶ b) {p q : b ⟶ c} (i : p ≅ q) :
    whiskerLeftIso k i.symm = (whiskerLeftIso k i).symm := by
  apply Iso.ext
  rfl

variable {F₀ F₁ G₀ G₁ : A ⥤ᵖ B} {R T : B ⥤ᵖ C}

/-- Both projection composition caps of an entire comparison of two composable words. -/
def interchangerRectangleProjection (Q : B ⥤ᵖ C) {x : F₀ ⟶ G₀} {b : G₀ ⟶ G₁} {a : F₀ ⟶ F₁} {y : F₁ ⟶ G₁}
    (s : x ≫ b ≅ a ≫ y) : pfWhiskerRight x Q ≫ pfWhiskerRight b Q ≅ pfWhiskerRight a Q ≫ pfWhiskerRight y Q :=
  (pfWhiskerRightVcomp x b Q).symm ≪≫ pfWhiskerRightIso Q s ≪≫ pfWhiskerRightVcomp a y Q

/-- The two actual interchangers with their three inner associativity caps. -/
def interchangerRectangleLeg {H₀ H₁ H₂ : A ⥤ᵖ B} (x : H₀ ⟶ H₁) (b : H₁ ⟶ H₂) (α : R ⟶ T) :
    ((pfWhiskerRight x R ≫ pfWhiskerRight b R) ≫ pfWhiskerLeft H₂ α) ≅
      (pfWhiskerLeft H₀ α ≫ (pfWhiskerRight x T ≫ pfWhiskerRight b T)) :=
  (α_ (pfWhiskerRight x R) (pfWhiskerRight b R) (pfWhiskerLeft H₂ α)) ≪≫
    whiskerLeftIso (pfWhiskerRight x R) (interchanger b α) ≪≫
    (α_ (pfWhiskerRight x R) (pfWhiskerLeft H₁ α) (pfWhiskerRight b T)).symm ≪≫
    whiskerRightIso (interchanger x α) (pfWhiskerRight b T) ≪≫
    (α_ (pfWhiskerLeft H₀ α) (pfWhiskerRight x T) (pfWhiskerRight b T))

/-- Full naturality of the original interchanger across a rectangle, with both projected composition caps. -/
theorem interchanger_rectangle {x : F₀ ⟶ G₀} {b : G₀ ⟶ G₁} {a : F₀ ⟶ F₁} {y : F₁ ⟶ G₁}
    (s : x ≫ b ≅ a ≫ y) (α : R ⟶ T) :
    whiskerRightIso (interchangerRectangleProjection R s) (pfWhiskerLeft G₁ α) ≪≫
        interchangerRectangleLeg a y α =
      interchangerRectangleLeg x b α ≪≫
        whiskerLeftIso (pfWhiskerLeft F₀ α) (interchangerRectangleProjection T s) := by
  have h : whiskerRightIso (pfWhiskerRightIso R s) (pfWhiskerLeft G₁ α) ≪≫ interchanger (a ≫ y) α =
      interchanger (x ≫ b) α ≪≫ whiskerLeftIso (pfWhiskerLeft F₀ α) (pfWhiskerRightIso T s) := by
    apply Iso.ext
    exact interchanger_nat_left s.hom α
  have expand {K₀ K₁ K₂ : A ⥤ᵖ B} (k : K₀ ⟶ K₁) (l : K₁ ⟶ K₂) :
      interchanger (k ≫ l) α =
        whiskerRightIso (pfWhiskerRightVcomp k l R) (pfWhiskerLeft K₂ α) ≪≫
        interchangerRectangleLeg k l α ≪≫
        (whiskerLeftIso (pfWhiskerLeft K₀ α) (pfWhiskerRightVcomp k l T)).symm := by
    rw [interchanger_comp, interchangerCompositePaste, interchangerRectangleLeg, left_symm]
    simp only [Iso.trans_assoc]
  rw [expand a y, expand x b] at h
  have h' := removeCaps
    (whiskerRightIso (pfWhiskerRightVcomp x b R) (pfWhiskerLeft G₁ α))
    (whiskerRightIso (pfWhiskerRightVcomp a y R) (pfWhiskerLeft G₁ α))
    (whiskerLeftIso (pfWhiskerLeft F₀ α) (pfWhiskerRightVcomp x b T))
    (whiskerLeftIso (pfWhiskerLeft F₀ α) (pfWhiskerRightVcomp a y T))
    (whiskerRightIso (pfWhiskerRightIso R s) (pfWhiskerLeft G₁ α))
    (whiskerLeftIso (pfWhiskerLeft F₀ α) (pfWhiskerRightIso T s))
    (interchangerRectangleLeg x b α) (interchangerRectangleLeg a y α) (by
      simpa only [Iso.trans_assoc] using h)
  unfold interchangerRectangleProjection
  rw [right_trans, right_trans, right_symm, left_trans, left_trans, left_symm]
  simpa only [Iso.trans_assoc] using h'

end CategoryTheory.Pseudofunctor
