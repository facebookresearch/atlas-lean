/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.AssociativeUnitActions

/-! # Identity image caps for rectangles of invertible bicategorical two-cells -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u v w

open CategoryTheory Bicategory
open scoped Bicategory

namespace CategoryTheory.Bicategory.NormalizedRectangle

open AssociativeUnitActions

variable {B : Type u} [Bicategory.{w, v} B]

/-- Normalize the two vertical sides of the whole given square, keeping both unit origins. -/
def normalize {A C : B} {x : A ⟶ A} {y : C ⟶ C} (u : x ≅ 𝟙 A) (v : y ≅ 𝟙 C)
    {f g : A ⟶ C} (j : x ≫ g ≅ f ≫ y) : f ≅ g :=
  (rightCanonical y v f).symm ≪≫ j.symm ≪≫ leftCanonical x u g

end CategoryTheory.Bicategory.NormalizedRectangle
