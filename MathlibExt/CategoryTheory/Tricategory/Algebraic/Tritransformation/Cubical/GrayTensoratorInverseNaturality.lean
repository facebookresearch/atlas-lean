/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
import MathlibExt.CategoryTheory.Tricategory.Gray

/-! # Both naturality squares of the actual inverse Gray tensorator -/

noncomputable section

namespace CategoryTheory.Gurski.CubicalTritransformation

open Category Bicategory
open scoped GrayCategoryStruct

universe xT wT vT uT

variable {T : Type uT} [GrayCategory.{xT, wT, vT} T]

attribute [local instance] GrayCategoryStruct.homBicategory GrayCategoryStruct.homStrict

/-- The inverse first-variable square retains both actual tensorators and the given three-cell. -/
theorem grayTensoratorInvNaturalityLeft {a b c : T} {f f' : a ⟶ b}
    {g g' : b ⟶ c} {η η' : f ⟶ f'} (Γ : η ⟶ η') (θ : g ⟶ g') :
    ((f ◁ₖ θ) ◁ (Γ ▷₃ₖ g')) ≫ (GrayCategory.tensorator η' θ).inv =
      (GrayCategory.tensorator η θ).inv ≫ ((Γ ▷₃ₖ g) ▷ (f' ◁ₖ θ)) := by
  apply (Iso.comp_inv_eq (GrayCategory.tensorator η' θ)).mpr
  rw [Category.assoc, GrayCategory.tensorator_naturality_left, Iso.inv_hom_id_assoc]

/-- The inverse second-variable square keeps the complete arbitrary input three-cell. -/
theorem grayTensoratorInvNaturalityRight {a b c : T} {f f' : a ⟶ b}
    {g g' : b ⟶ c} (η : f ⟶ f') {θ θ' : g ⟶ g'} (Δ : θ ⟶ θ') :
    ((f ◁₃ₖ Δ) ▷ (η ▷ₖ g')) ≫ (GrayCategory.tensorator η θ').inv =
      (GrayCategory.tensorator η θ).inv ≫ ((η ▷ₖ g) ◁ (f' ◁₃ₖ Δ)) := by
  apply (Iso.comp_inv_eq (GrayCategory.tensorator η θ')).mpr
  rw [Category.assoc, GrayCategory.tensorator_naturality_right, Iso.inv_hom_id_assoc]

end CategoryTheory.Gurski.CubicalTritransformation
