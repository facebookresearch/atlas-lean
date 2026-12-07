/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/
module

public import MathlibExt.CategoryTheory.Tricategory.Gray.SourceModel.ComponentCubicalData

/-! Simultaneous cubical naturality of the entire original component tensorator. -/

@[expose] public section

namespace CategoryTheory.GrayCategory

open Category Bicategory GrayCategoryStruct

universe x w v u

attribute [local instance] GrayCategoryStruct.homBicategory
attribute [local instance] GrayCategoryStruct.homStrict

variable {T : Type u} [GrayCategory.{x, w, v} T]

/-- Gurski's simultaneous naturality follows from both full original tensorator squares. -/
theorem sourceCubicalData_naturality {a b c : T}
    {p p' : a ⟶ b} {eta eta' : p ⟶ p'} (gamma : eta ⟶ eta')
    {q q' : b ⟶ c} {theta theta' : q ⟶ q'} (delta : theta ⟶ theta') :
    (((gamma ▷₃ₖ q) ▷ (p' ◁ₖ theta)) ≫
        ((eta' ▷ₖ q) ◁ (p' ◁₃ₖ delta))) ≫ (tensorator eta' theta').hom =
      (tensorator eta theta).hom ≫
        (((p ◁₃ₖ delta) ▷ (eta ▷ₖ q')) ≫ ((p ◁ₖ theta') ◁ (gamma ▷₃ₖ q'))) := by
  rw [Category.assoc, GrayCategory.tensorator_naturality_right,
    ← Category.assoc, GrayCategory.tensorator_naturality_left, Category.assoc]
  rw [← Bicategory.whisker_exchange]

end CategoryTheory.GrayCategory

#print axioms CategoryTheory.GrayCategory.sourceCubicalData_naturality
