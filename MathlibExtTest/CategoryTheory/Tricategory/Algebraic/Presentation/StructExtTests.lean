/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
import MathlibExt.CategoryTheory.Tricategory.Algebraic.Presentation.StructExt

/-!
# Typed interface checks for the native structural field equations

Two `TricategoryStruct` data on a fixed type are equal as soon as their four
whole fields agree: the underlying quivers are equal, and the hom-bicategory
family, the unit family and the composition family agree heterogeneously. The
reflexive field equations give back the identity equation on a single structure.
-/

namespace CategoryTheory.Gurski.Presentation

universe x w v u

/-- The complete quiver, hom bicategories, units and composition identify the whole
`TricategoryStruct`. -/
example {T : Type u}
    (S₀ S₁ : TricategoryStruct.{x, w, v, u} T)
    (hQ : S₀.toQuiver = S₁.toQuiver)
    (hH : HEq (@TricategoryStruct.homBicategory T S₀) (@TricategoryStruct.homBicategory T S₁))
    (hI : HEq (@TricategoryStruct.id' T S₀) (@TricategoryStruct.id' T S₁))
    (hC : HEq (@TricategoryStruct.comp' T S₀) (@TricategoryStruct.comp' T S₁)) : S₀ = S₁ :=
  nativeStruct_eq_of_fields S₀ S₁ hQ hH hI hC

/-- The reflexive field equations give the identity equation. -/
example {T : Type u} (S : TricategoryStruct.{x, w, v, u} T) : S = S :=
  nativeStruct_eq_of_fields S S rfl HEq.rfl HEq.rfl HEq.rfl

end CategoryTheory.Gurski.Presentation
