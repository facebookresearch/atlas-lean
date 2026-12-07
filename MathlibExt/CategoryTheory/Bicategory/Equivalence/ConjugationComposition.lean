/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Bicategory.Equivalence.Specified

/-!
# Composition through chosen bicategorical equivalences

Conjugating a composable pair of one-cells inserts a chosen inverse and
forward cell at their common endpoint. The chosen counit cancels those
two cells. This construction uses specified equivalences and needs no
triangle identity. All three bicategory universes remain independent.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u v w

namespace CategoryTheory.Bicategory.SpecifiedEquivalence

open CategoryTheory Bicategory
open scoped Bicategory

variable {B : Type u} [Bicategory.{w, v} B]
  {a₀ a₁ a₂ b₀ b₁ b₂ : B}

/-- Move a one-cell through the supplied forward and inverse endpoint cells. -/
def conjugate (e₀ : SpecifiedEquivalence a₀ b₀)
    (e₁ : SpecifiedEquivalence a₁ b₁) (f : b₀ ⟶ b₁) : a₀ ⟶ a₁ :=
  (e₀.hom ≫ f) ≫ e₁.inv

/-- Composition cancels the chosen counit at the shared endpoint. -/
def conjugateCompIso (e₀ : SpecifiedEquivalence a₀ b₀)
    (e₁ : SpecifiedEquivalence a₁ b₁) (e₂ : SpecifiedEquivalence a₂ b₂)
    (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) :
    conjugate e₀ e₁ f ≫ conjugate e₁ e₂ g ≅ conjugate e₀ e₂ (f ≫ g) := by
  dsimp only [conjugate]
  exact Iso.refl (((e₀.hom ≫ f) ≫ e₁.inv) ≫ ((e₁.hom ≫ g) ≫ e₂.inv)) ≪⊗≫
    whiskerLeftIso (e₀.hom ≫ f)
      (whiskerRightIso e₁.counit (g ≫ e₂.inv)) ≪⊗≫
    Iso.refl ((e₀.hom ≫ (f ≫ g)) ≫ e₂.inv)

/-- The chosen unit contracts the conjugate of an identity one-cell. -/
def conjugateIdIso (e : SpecifiedEquivalence a₀ b₀) :
    conjugate e e (𝟙 b₀) ≅ 𝟙 a₀ := by
  dsimp only [conjugate]
  exact Iso.refl ((e.hom ≫ 𝟙 b₀) ≫ e.inv) ≪⊗≫ e.unit.symm ≪⊗≫ Iso.refl (𝟙 a₀)

end CategoryTheory.Bicategory.SpecifiedEquivalence
