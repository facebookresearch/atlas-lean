/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.NormalizedIdentityTriangleComparisons
import Mathlib.CategoryTheory.EqToHom

/-!
# Whole identity triangle readbacks under exact hom equalities

All three complete original hom equalities retype the actual full
triangle. The SAME original identity normalizations are retained after
their precise equality caps, including all hom and inverse components.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u v w

open CategoryTheory
open scoped Bicategory

namespace CategoryTheory.Bicategory.NormalizedIdentityTriangles

variable {B : Type u} [Bicategory.{w, v} B] {x : B}

/-- The complete original triangle is retained at its three actual hom equality records. -/
def retypeTriangle {f₀₁ f₁₂ f₀₂ g₀₁ g₁₂ g₀₂ : x ⟶ x}
    (h₀₁ : f₀₁ = g₀₁) (h₁₂ : f₁₂ = g₁₂) (h₀₂ : f₀₂ = g₀₂) (t : g₀₁ ≫ g₁₂ ≅ g₀₂) :
    f₀₁ ≫ f₁₂ ≅ f₀₂ := by
  cases h₀₁
  cases h₁₂
  cases h₀₂
  exact t

/-- The SAME whole triangle Iso and both full modification directions survive their actual retyping. -/
theorem retypeTriangle_heq {f₀₁ f₁₂ f₀₂ g₀₁ g₁₂ g₀₂ : x ⟶ x}
    (h₀₁ : f₀₁ = g₀₁) (h₁₂ : f₁₂ = g₁₂) (h₀₂ : f₀₂ = g₀₂) (t : g₀₁ ≫ g₁₂ ≅ g₀₂) :
    HEq (retypeTriangle h₀₁ h₁₂ h₀₂ t) t := by
  cases h₀₁
  cases h₁₂
  cases h₀₂
  rfl

/-- The actual three identity normalizations with their SAME equality caps give exactly the full original retyped
    triangle. -/
theorem retype_triangle {f₀₁ f₁₂ f₀₂ g₀₁ g₁₂ g₀₂ : x ⟶ x}
    (h₀₁ : f₀₁ = g₀₁) (h₁₂ : f₁₂ = g₁₂) (h₀₂ : f₀₂ = g₀₂)
    (i₀₁ : g₀₁ ≅ 𝟙 x) (i₁₂ : g₁₂ ≅ 𝟙 x) (i₀₂ : g₀₂ ≅ 𝟙 x) :
    triangle (eqToIso h₀₁ ≪≫ i₀₁) (eqToIso h₁₂ ≪≫ i₁₂) (eqToIso h₀₂ ≪≫ i₀₂) =
      retypeTriangle h₀₁ h₁₂ h₀₂ (triangle i₀₁ i₁₂ i₀₂) := by
  cases h₀₁
  cases h₁₂
  cases h₀₂
  simp [retypeTriangle]

end CategoryTheory.Bicategory.NormalizedIdentityTriangles
