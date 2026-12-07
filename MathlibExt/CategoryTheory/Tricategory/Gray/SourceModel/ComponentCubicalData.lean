/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/
module

public import MathlibExt.CategoryTheory.Tricategory.Gray.SourceModel.ComponentAxes
public import MathlibExt.CategoryTheory.Tricategory.Gray.Cubical

/-!
# The original component data in Gurski's cubical factor order

The first source factor is the later hom and the second source factor is
the earlier hom. Both axes and the positive interchanger retain the full
original component values.
-/

@[expose] public section

namespace CategoryTheory.GrayCategory

open Bicategory GrayCategoryStruct

universe x w v u

attribute [local instance] GrayCategoryStruct.homBicategory
attribute [local instance] GrayCategoryStruct.homStrict

variable {T : Type u} [GrayCategory.{x, w, v} T]

/-- The actual strict axes and tensorator in the source's reversed factor order. -/
def sourceCubicalData (a b c : T) :
    Gray.CubicalData (b ⟶ c) (a ⟶ b) (a ⟶ c) (fun q p => p ≫ q) where
  left p := leftWhiskeringStrictFunctor p c
  right q := rightWhiskeringStrictFunctor a q
  γ := fun {_ _} theta {_ _} eta => GrayCategory.tensorator eta theta

/-- The full original tensorator, including its inverse, is unchanged in the cubical data. -/
theorem sourceCubicalData_tensorator {a b c : T} {p p' : a ⟶ b} {q q' : b ⟶ c}
    (eta : p ⟶ p') (theta : q ⟶ q') :
    (sourceCubicalData a b c).γ theta eta = GrayCategory.tensorator eta theta := rfl

end CategoryTheory.GrayCategory

#print axioms CategoryTheory.GrayCategory.sourceCubicalData
#print axioms CategoryTheory.GrayCategory.sourceCubicalData_tensorator
