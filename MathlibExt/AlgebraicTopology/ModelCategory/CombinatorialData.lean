/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.CofibrantlyGenerated
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable

/-!
# Original fixed-cardinal combinatorial data

This predicate retains the original common regular cardinal, local
presentability and complete generation datum. No witness or model is installed.
-/

@[expose] public section

universe w v u

open CategoryTheory

namespace HomotopicalAlgebra

/-- A model category is combinatorial relative to a universe when local
presentability and two explicit generating families can be witnessed at one
regular cardinal. -/
@[pp_with_univ]
class IsCombinatorialModelCategory
    (C : Type u) [Category.{v} C] [ModelCategory C] : Prop where
  exists_cardinal :
    ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular)
      (_ : OrderBot κ.ord.ToType),
      IsCardinalLocallyPresentable C κ ∧
        Nonempty (CofibrantGenerationData C κ)

end HomotopicalAlgebra
