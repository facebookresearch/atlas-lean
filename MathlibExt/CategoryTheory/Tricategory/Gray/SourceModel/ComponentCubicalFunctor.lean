/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/
module

public import MathlibExt.CategoryTheory.Tricategory.Gray.SourceModel.ComponentCubicalNaturality
public import MathlibExt.CategoryTheory.Tricategory.Gray.SourceModel.ComponentCubicalUnits
public import MathlibExt.CategoryTheory.Tricategory.Gray.SourceModel.ComponentCubicalAdditivity
public import MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.NormalPseudofunctor

/-!
# Full source-order cubical composition of a component Gray-category

The actual strict axes and positive tensorator satisfy all five cubical
conditions. The forward normal-product construction retains the original
tensorator comparisons.
-/

@[expose] public section

namespace CategoryTheory.GrayCategory

open Bicategory GrayCategoryStruct

universe x w v u

attribute [local instance] GrayCategoryStruct.homBicategory
attribute [local instance] GrayCategoryStruct.homStrict

variable {T : Type u} [GrayCategory.{x, w, v} T]

/-- All five source cubical laws hold for the original component axes and tensorator. -/
theorem sourceCubicalData_isCubical (a b c : T) :
    Gray.IsCubical (sourceCubicalData a b c) where
  γ_id_left := fun {q} {_ _} eta => sourceCubicalData_id_first q eta
  γ_id_right := fun {_ _} theta p => sourceCubicalData_id_second theta p
  γ_naturality := fun {_ _} {_ _} delta {_ _} {_ _} gamma =>
    by
      simpa only [sourceCubicalData, leftWhiskeringStrictFunctor,
        rightWhiskeringStrictFunctor, Category.assoc] using
        (sourceCubicalData_naturality gamma delta)
  γ_comp_left := fun {_ _ _} theta theta' {_ _} eta =>
    sourceCubicalData_comp_first theta theta' eta
  γ_comp_right := fun {_ _} theta {_ _ _} eta eta' =>
    sourceCubicalData_comp_second theta eta eta'

/-- The complete original source-order cubical functor of component Gray composition. -/
def sourceCubicalFunctor (a b c : T) :
    Gray.CubicalFunctor (A := b ⟶ c) (B := a ⟶ b) (C := a ⟶ c)
      (fun q p => p ≫ q) where
  toCubicalData := sourceCubicalData a b c
  isCubical := sourceCubicalData_isCubical a b c

/-- The full standard normal pseudofunctor retains all original source-order component data. -/
def sourceNormalComposition (a b c : T) :
    Gray.NormalCubicalPseudofunctor (b ⟶ c) (a ⟶ b) (a ⟶ c) :=
  (sourceCubicalFunctor a b c).toNormalPseudofunctor

end CategoryTheory.GrayCategory

#print axioms CategoryTheory.GrayCategory.sourceCubicalData_isCubical
#print axioms CategoryTheory.GrayCategory.sourceCubicalFunctor
#print axioms CategoryTheory.GrayCategory.sourceNormalComposition
