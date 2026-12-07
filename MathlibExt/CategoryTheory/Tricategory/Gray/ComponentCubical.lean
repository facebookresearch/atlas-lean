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

public import MathlibExt.CategoryTheory.Tricategory.Gray.SourceModel.ComponentCubicalFunctor
public import MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.Swap

/-!
# Original component whiskering and cubical composition

The complete strict component maps and inverse tensorator cubical data retain
independent object, one-cell, two-cell and three-cell universes. Variable swap of
the existing source-order cubical functor supplies the data and all five laws.
-/

@[expose] public section

namespace CategoryTheory.Gray.Component

open Category Bicategory GrayCategoryStruct GrayCategoryOps

universe u v w x

variable {B : Type u} [GrayCategory.{x, w, v} B]

attribute [local instance] GrayCategoryStruct.homBicategory GrayCategoryStruct.homStrict

/-- Compatibility name for the swapped original source functor's inverse tensorator data. -/
def data (a b c : B) :
    CubicalData (a ⟶ b) (b ⟶ c) (a ⟶ c) (fun f g => f ≫ g) :=
  (GrayCategory.sourceCubicalFunctor a b c).swap.toCubicalData

/-- Compatibility name for all five laws supplied by the swapped original source functor. -/
theorem data_cubical (a b c : B) : IsCubical (data a b c) :=
  (GrayCategory.sourceCubicalFunctor a b c).swap.isCubical

end CategoryTheory.Gray.Component
