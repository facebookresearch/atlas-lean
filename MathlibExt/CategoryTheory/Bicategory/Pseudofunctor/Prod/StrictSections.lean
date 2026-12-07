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

public import Mathlib.CategoryTheory.Bicategory.Product

/-!
# Strictness of the existing fixed-axis inclusions

Mathlib already supplies both fixed-axis strictly unitary pseudofunctors.
Their comparison Isos become the prescribed equality Isos when the fixed
factor is strict. The underlying functors and all original comparisons are
retained.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.Prod

open Category

universe w₁ v₁ u₁ w₂ v₂ u₂

variable {A : Type u₁} [Bicategory.{w₁, v₁} A]
  {B : Type u₂} [Bicategory.{w₂, v₂} B]

section Left
variable [Bicategory.Strict B]

/-- The existing left section preserves composition when its fixed factor is strict. -/
theorem sectL_map_comp (b : B) {a₀ a₁ a₂ : A} (f : a₀ ⟶ a₁) (g : a₁ ⟶ a₂) :
    (sectL A b).map (f ≫ g) = (sectL A b).map f ≫ (sectL A b).map g := by
  change (f ≫ g, 𝟙 b) = (f ≫ g, 𝟙 b ≫ 𝟙 b)
  exact Prod.ext rfl (Category.id_comp (𝟙 b)).symm

/-- The existing left-section comparator is exactly its strict equality transport. -/
theorem sectL_mapComp_eq (b : B) {a₀ a₁ a₂ : A} (f : a₀ ⟶ a₁) (g : a₁ ⟶ a₂) :
    (sectL A b).mapComp f g = eqToIso (sectL_map_comp b f g) := by
  apply Iso.ext
  change (𝟙 (f ≫ g), (λ_ (𝟙 b)).inv) = eqToHom (sectL_map_comp b f g)
  apply Prod.ext <;> simp [Bicategory.Strict.leftUnitor_eqToIso] <;> rfl

/-- The given left section as a native strict pseudofunctor, with all comparison Isos retained. -/
def sectLStrict (b : B) : StrictPseudofunctor A (A × B) where
  toStrictlyUnitaryPseudofunctor := sectL A b
  map_comp := sectL_map_comp b
  mapComp_eq_eqToIso := sectL_mapComp_eq b

end Left

section Right
variable [Bicategory.Strict A]

/-- The existing right section preserves composition when its fixed factor is strict. -/
theorem sectR_map_comp (a : A) {b₀ b₁ b₂ : B} (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) :
    (sectR a B).map (f ≫ g) = (sectR a B).map f ≫ (sectR a B).map g := by
  change (𝟙 a, f ≫ g) = (𝟙 a ≫ 𝟙 a, f ≫ g)
  exact Prod.ext (Category.id_comp (𝟙 a)).symm rfl

/-- The existing right-section comparator is exactly its strict equality transport. -/
theorem sectR_mapComp_eq (a : A) {b₀ b₁ b₂ : B} (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) :
    (sectR a B).mapComp f g = eqToIso (sectR_map_comp a f g) := by
  apply Iso.ext
  change ((ρ_ (𝟙 a)).inv, 𝟙 (f ≫ g)) = eqToHom (sectR_map_comp a f g)
  apply Prod.ext <;> simp [Bicategory.Strict.rightUnitor_eqToIso] <;> rfl

/-- The given right section as a native strict pseudofunctor, retaining all original constraints. -/
def sectRStrict (a : A) : StrictPseudofunctor B (A × B) where
  toStrictlyUnitaryPseudofunctor := sectR a B
  map_comp := sectR_map_comp a
  mapComp_eq_eqToIso := sectR_mapComp_eq a

end Right

end CategoryTheory.Bicategory.Prod

#print axioms CategoryTheory.Bicategory.Prod.sectLStrict
#print axioms CategoryTheory.Bicategory.Prod.sectRStrict
