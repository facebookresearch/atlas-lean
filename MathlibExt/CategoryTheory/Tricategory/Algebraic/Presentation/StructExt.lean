/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/
module

public import MathlibExt.CategoryTheory.Tricategory.Basic

/-! Equality of complete native structural data from its four whole fields. -/

@[expose] public section

namespace CategoryTheory.Gurski.Presentation

universe x w v u

/-- The complete quiver, hom bicategories, units and composition identify the whole Struct. -/
theorem nativeStruct_eq_of_fields {T : Type u}
    (S₀ S₁ : TricategoryStruct.{x, w, v, u} T)
    (hQ : S₀.toQuiver = S₁.toQuiver)
    (hH : HEq (@TricategoryStruct.homBicategory T S₀) (@TricategoryStruct.homBicategory T S₁))
    (hI : HEq (@TricategoryStruct.id' T S₀) (@TricategoryStruct.id' T S₁))
    (hC : HEq (@TricategoryStruct.comp' T S₀) (@TricategoryStruct.comp' T S₁)) : S₀ = S₁ := by
  cases S₀
  cases S₁
  cases hQ
  cases (eq_of_heq hH)
  cases (eq_of_heq hI)
  cases (eq_of_heq hC)
  rfl

end CategoryTheory.Gurski.Presentation
