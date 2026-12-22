/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.ModelCategory.CofibrantlyGenerated
public import MathlibExt.CategoryTheory.SmallObject.RelativeSourceSmallness

/-!
# Relative cells from the given generating cofibrations are cofibrations

Use the original generating family and lifting class, not a separately chosen
factorization or an isomorphic presentation of the arrow.
-/

@[expose] public section

set_option autoImplicit false

universe w u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty

namespace HomotopicalAlgebra.CellularLocalizationSmallness

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData C κ)

/-- Every original relative I-cell map is an original cofibration. -/
theorem relativeCellMaps_le_cofibrations :
    SmallObject.relativeCellMaps.{w} d.I ≤ cofibrations C := by
  have hleft : d.I.rlp.llp = cofibrations C := by
    rw [d.I_rlp, trivialFibrations_llp]
  rw [← hleft]
  exact d.I.transfiniteCompositions_pushouts_coproducts_le_llp_rlp


end HomotopicalAlgebra.CellularLocalizationSmallness
