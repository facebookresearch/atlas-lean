/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


/-
Author: @toskua
-/

module

public import MathlibExt.CategoryTheory.Bicategory.Pasting.EndpointIsoCongruence

/-!
# Two-factor naturality under proved component equalities

Proved equalities of the four factor components, together with the whole
factor naturality Isos, retain the hom of their complete binary paste.
-/

@[expose] public section

namespace CategoryTheory.Bicategory

open Category

universe w v u

/-- The binary naturality paste preserves four component equalities and both whole Isos. -/
theorem twoFactorNaturalityIso_hom_heq_of_factor_eqs
    {D : Type u} [Bicategory.{w, v} D] {o₀ o₁ o₂ o₃ o₄ o₅ : D}
    {X : o₀ ⟶ o₁} {Y : o₂ ⟶ o₃} {Z : o₄ ⟶ o₅}
    {p₀ q₀ : o₀ ⟶ o₂} {p₁ q₁ : o₁ ⟶ o₃}
    {r₀ s₀ : o₂ ⟶ o₄} {r₁ s₁ : o₃ ⟶ o₅}
    (hp₀ : p₀ = q₀) (hp₁ : p₁ = q₁) (hr₀ : r₀ = s₀) (hr₁ : r₁ = s₁)
    (n₁ : X ≫ p₁ ≅ p₀ ≫ Y) (n₂ : Y ≫ r₁ ≅ r₀ ≫ Z)
    (m₁ : X ≫ q₁ ≅ q₀ ≫ Y) (m₂ : Y ≫ s₁ ≅ s₀ ≫ Z)
    (h₁ : HEq n₁ m₁) (h₂ : HEq n₂ m₂) :
    HEq (twoFactorNaturalityIso n₁ n₂).hom (twoFactorNaturalityIso m₁ m₂).hom := by
  cases hp₀
  cases hp₁
  cases hr₀
  cases hr₁
  exact heq_of_eq (congrArg Iso.hom (eq_of_heq
    (twoFactorNaturalityIso_heq rfl rfl rfl rfl rfl rfl rfl h₁ h₂)))

end CategoryTheory.Bicategory
