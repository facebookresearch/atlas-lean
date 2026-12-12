/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.NormalizedRectangleUnitCaps
import MathlibExt.CategoryTheory.Bicategory.NormalizedRectanglePasting

/-! # Clients for identity-cap normalization of bicategorical rectangles

Arbitrary-data clients for the two rectangle modules: the cap that normalizes
the two vertical sides of a square whose sides carry identity images, the two
routes across the remaining edges of a rectangle, and the statement that a
commuting rectangle stays commuting after its four identity images are
cancelled.  Every client keeps the library generality: an arbitrary bicategory
in arbitrary universes, arbitrary objects and 1-cells, and only the invertible
2-cells the library statement takes.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u v w

open CategoryTheory Bicategory
open scoped Bicategory

namespace MathlibExtTest.NormalizedRectanglePasting

open CategoryTheory.Bicategory.AssociativeUnitActions
open CategoryTheory.Bicategory.NormalizedRectangle

#check @CategoryTheory.Bicategory.NormalizedRectangle.normalize
#check @CategoryTheory.Bicategory.NormalizedRectangle.rectangleLeft
#check @CategoryTheory.Bicategory.NormalizedRectangle.rectangleRight
#check @CategoryTheory.Bicategory.NormalizedRectangle.rectangle_normalizes

variable {B : Type u} [Bicategory.{w, v} B]

/-- The normalized square is the composite of the two identity caps around the
inverse of the given square. -/
example {A C : B} {x : A ⟶ A} {y : C ⟶ C} (u : x ≅ 𝟙 A) (v : y ≅ 𝟙 C)
    {f g : A ⟶ C} (j : x ≫ g ≅ f ≫ y) :
    normalize u v j = (rightCanonical y v f).symm ≪≫ j.symm ≪≫ leftCanonical x u g :=
  rfl

/-- Normalization of a square with identity sides lands in the hom-category of
the two remaining 1-cells. -/
example {A C : B} {x : A ⟶ A} {y : C ⟶ C} (u : x ≅ 𝟙 A) (v : y ≅ 𝟙 C)
    {f g : A ⟶ C} (j : x ≫ g ≅ f ≫ y) : f ≅ g :=
  normalize u v j

section Edges

variable {R₀ R₁ T₀ T₁ R₀' R₁' T₀' T₁' : B}
  {x₀ : R₀ ⟶ R₀'} {y₀ : R₁ ⟶ R₁'} {x₁ : T₀ ⟶ T₀'} {y₁ : T₁ ⟶ T₁'}
  {a₀ : R₀ ⟶ R₁} {b₀ : R₀' ⟶ R₁'} {a₁ : T₀ ⟶ T₁} {b₁ : T₀' ⟶ T₁'}
  {d₀ : R₀ ⟶ T₀} {c₀ : R₀' ⟶ T₀'} {d₁ : R₁ ⟶ T₁} {c₁ : R₁' ⟶ T₁'}

/-- Both routes across the remaining edges share their source and target. -/
example (x : x₀ ≫ c₀ ≅ d₀ ≫ x₁) (b : b₀ ≫ c₁ ≅ c₀ ≫ b₁)
    (θ₁ : x₁ ≫ b₁ ≅ a₁ ≫ y₁) :
    (x₀ ≫ b₀) ≫ c₁ ≅ d₀ ≫ (a₁ ≫ y₁) :=
  rectangleLeft x b θ₁

example (y : y₀ ≫ c₁ ≅ d₁ ≫ y₁) (a : a₀ ≫ d₁ ≅ d₀ ≫ a₁)
    (θ₀ : x₀ ≫ b₀ ≅ a₀ ≫ y₀) :
    (x₀ ≫ b₀) ≫ c₁ ≅ d₀ ≫ (a₁ ≫ y₁) :=
  rectangleRight y a θ₀

end Edges

section Rectangle

variable {R₀ R₁ T₀ T₁ : B}
  {x₀ : R₀ ⟶ R₀} {y₀ : R₁ ⟶ R₁} {x₁ : T₀ ⟶ T₀} {y₁ : T₁ ⟶ T₁}
  {a₀ b₀ : R₀ ⟶ R₁} {a₁ b₁ : T₀ ⟶ T₁}
  {d₀ c₀ : R₀ ⟶ T₀} {d₁ c₁ : R₁ ⟶ T₁}

/-- A commuting rectangle of invertible 2-cells stays commuting after the four
identity images on its sides are cancelled. -/
example (x : x₀ ≫ c₀ ≅ d₀ ≫ x₁) (y : y₀ ≫ c₁ ≅ d₁ ≫ y₁)
    (a : a₀ ≫ d₁ ≅ d₀ ≫ a₁) (b : b₀ ≫ c₁ ≅ c₀ ≫ b₁)
    (θ₀ : x₀ ≫ b₀ ≅ a₀ ≫ y₀) (θ₁ : x₁ ≫ b₁ ≅ a₁ ≫ y₁)
    (u₀ : x₀ ≅ 𝟙 R₀) (v₀ : y₀ ≅ 𝟙 R₁) (u₁ : x₁ ≅ 𝟙 T₀) (v₁ : y₁ ≅ 𝟙 T₁)
    (h : rectangleLeft x b θ₁ = rectangleRight y a θ₀) :
    whiskerRightIso (normalize u₀ v₀ θ₀) d₁ ≪≫ whiskerLeftIso b₀ (normalize v₀ v₁ y) ≪≫ b =
      a ≪≫ whiskerRightIso (normalize u₀ u₁ x) a₁ ≪≫
        whiskerLeftIso c₀ (normalize u₁ v₁ θ₁) :=
  rectangle_normalizes x y a b θ₀ θ₁ u₀ v₀ u₁ v₁ h

end Rectangle

#print axioms CategoryTheory.Bicategory.NormalizedRectangle.rectangle_normalizes

end MathlibExtTest.NormalizedRectanglePasting
