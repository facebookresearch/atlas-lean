/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# The actual horizontal paste under retained component isomorphisms

Associator naturality moves the three original component comparisons
through the complete two-square paste. The middle inverse/hom pair
cancels literally; both outside component maps remain unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u v w

open CategoryTheory Bicategory
open scoped Bicategory

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]
  {a₀ a₁ a₂ b₀ b₁ b₂ : B}
  (f : a₀ ⟶ a₁) (g : a₁ ⟶ a₂) (f' : b₀ ⟶ b₁) (g' : b₁ ⟶ b₂)
  {c₀ t₀ : a₀ ⟶ b₀} {c₁ t₁ : a₁ ⟶ b₁} {c₂ t₂ : a₂ ⟶ b₂}
  (κ₀ : c₀ ≅ t₀) (κ₁ : c₁ ≅ t₁) (κ₂ : c₂ ≅ t₂)
  (N : f ≫ t₁ ≅ t₀ ≫ f') (M : g ≫ t₂ ≅ t₁ ≫ g')

/-- The entire two-square pasting with its three original associators. -/
def horizontalNaturalityPaste : (f ≫ g) ≫ t₂ ≅ t₀ ≫ (f' ≫ g') :=
  α_ f g t₂ ≪≫ whiskerLeftIso f M ≪≫ (α_ f t₁ g').symm ≪≫
    whiskerRightIso N g' ≪≫ α_ t₀ f' g'

/-- Retyping the three components gives the SAME outside paste and cancels its actual middle comparison. -/
theorem horizontalNaturalityPaste_componentTransport :
    horizontalNaturalityPaste f g f' g'
      (whiskerLeftIso f κ₁ ≪≫ N ≪≫ whiskerRightIso κ₀.symm f')
      (whiskerLeftIso g κ₂ ≪≫ M ≪≫ whiskerRightIso κ₁.symm g') =
      whiskerLeftIso (f ≫ g) κ₂ ≪≫ horizontalNaturalityPaste f g f' g' N M ≪≫
        whiskerRightIso κ₀.symm (f' ≫ g') := by
  apply Iso.ext
  simp only [horizontalNaturalityPaste, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeft_comp, comp_whiskerRight,
    Category.assoc]
  rw [← associator_naturality_right_assoc, associator_inv_naturality_middle_assoc]
  have hcancel (k : (f ≫ t₁) ≫ g' ⟶ c₀ ≫ (f' ≫ g')) :
      (f ◁ κ₁.inv) ▷ g' ≫ (f ◁ κ₁.hom) ▷ g' ≫ k = k := by
    rw [← Category.assoc]
    exact (congrArg (fun z => z ≫ k)
      (whiskerRightIso (whiskerLeftIso f κ₁) g').inv_hom_id).trans (Category.id_comp _)
  rw [hcancel]
  rw [associator_naturality_left]

end CategoryTheory.Bicategory
