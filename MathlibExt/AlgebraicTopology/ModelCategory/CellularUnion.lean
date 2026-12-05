/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.ModelCategory.EffectiveCellularUnion
public import MathlibExt.AlgebraicTopology.ModelCategory.CellularSource

/-!
# The original same-ordinal cellular union for a cellular source

Use the same union construction and inclusions with the effective-cofibration
witness of the given cellular source. The original support, chosen cell
presentations and cardinal count remain unchanged.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe w u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty

namespace HomotopicalAlgebra.CellularSubcomplexExtension

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData C κ)
  {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {X Y : C} {f : X ⟶ Y}
  (c : RelativeCellComplex.{w} (fun _ : O => d.I.homFamily) f)
  (h : CellularSource d) (t : CellularSubcomplex c)

include h in
@[inherit_doc HomotopicalAlgebra.EffectiveCellularSubcomplexExtension.inclusionCofibration]
theorem inclusionCofibration : cofibrations C t.inclusion :=
  EffectiveCellularSubcomplexExtension.inclusionCofibration d c h.effectiveCofibrations t

end HomotopicalAlgebra.CellularSubcomplexExtension

namespace HomotopicalAlgebra.CellularUnion

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  {d : CofibrantGenerationData C κ}
  {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {X Y : C} {f : X ⟶ Y}
  {c : RelativeCellComplex.{w} (fun _ : O => d.I.homFamily) f}
  {I : Type w} (t : I → CellularSubcomplex c)

@[inherit_doc HomotopicalAlgebra.EffectiveCellularUnion.pieceComparison]
abbrev pieceComparison.{api_level_0, api_level_1, api_level_2} :=
  @HomotopicalAlgebra.EffectiveCellularUnion.pieceComparison.{api_level_0, api_level_1, api_level_2}

variable [HasColimitsOfSize.{w, w} C]

@[inherit_doc HomotopicalAlgebra.EffectiveCellularUnion.obj]
abbrev obj.{api_level_0, api_level_1, api_level_2} :=
  @HomotopicalAlgebra.EffectiveCellularUnion.obj.{api_level_0, api_level_1, api_level_2}

@[inherit_doc HomotopicalAlgebra.EffectiveCellularUnion.root]
abbrev root.{api_level_0, api_level_1, api_level_2} :=
  @HomotopicalAlgebra.EffectiveCellularUnion.root.{api_level_0, api_level_1, api_level_2}

@[inherit_doc HomotopicalAlgebra.EffectiveCellularUnion.inclusion]
abbrev inclusion.{api_level_0, api_level_1, api_level_2} :=
  @HomotopicalAlgebra.EffectiveCellularUnion.inclusion.{api_level_0, api_level_1, api_level_2}

@[inherit_doc HomotopicalAlgebra.EffectiveCellularUnion.comparison]
abbrev comparison.{api_level_0, api_level_1, api_level_2} :=
  @HomotopicalAlgebra.EffectiveCellularUnion.comparison.{api_level_0, api_level_1, api_level_2}

@[reassoc]
theorem inclusion_comparison (i : I) (cut : Option O) :
    inclusion t i cut ≫ comparison t cut = pieceComparison t i cut := by
  exact @HomotopicalAlgebra.EffectiveCellularUnion.inclusion_comparison
    C _ _ κ _ _ d O _ _ _ _ X Y f c I t _ i cut

@[inherit_doc HomotopicalAlgebra.EffectiveCellularUnion.complex]
abbrev complex (h : CellularSource d) :
    RelativeCellComplex.{w} (fun _ : O => d.I.homFamily) (root t none) := by
  exact @HomotopicalAlgebra.EffectiveCellularUnion.complex C _ _ κ _ _ d O _ _ _ _ X Y f c I t _
    (h.effectiveCofibrations)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
@[inherit_doc HomotopicalAlgebra.EffectiveCellularUnion.unionSubcomplex]
abbrev unionSubcomplex (h : CellularSource d) : CellularSubcomplex c := by
  exact @HomotopicalAlgebra.EffectiveCellularUnion.unionSubcomplex
    C _ _ κ _ _ d O _ _ _ _ X Y f c I t _
    (h.effectiveCofibrations)

@[inherit_doc HomotopicalAlgebra.EffectiveCellularUnion.pieceSubcomplex]
def pieceSubcomplex (h : CellularSource d) (i : I) : CellularSubcomplex (complex t h) := by
  exact @HomotopicalAlgebra.EffectiveCellularUnion.pieceSubcomplex
    C _ _ κ _ _ d O _ _ _ _ X Y f c I t _
    (h.effectiveCofibrations) i

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
@[inherit_doc HomotopicalAlgebra.EffectiveCellularUnion.union_support]
theorem union_support (h : CellularSource d) :
    (unionSubcomplex t h).support = ⋃ i : I, (t i).support := by
  exact @HomotopicalAlgebra.EffectiveCellularUnion.union_support
    C _ _ κ _ _ d O _ _ _ _ X Y f c I t _
    (h.effectiveCofibrations)

@[inherit_doc HomotopicalAlgebra.EffectiveCellularUnion.union_cells_cardinal_le]
theorem union_cells_cardinal_le (h : CellularSource d) :
    Cardinal.mk (complex t h).Cells ≤
      Cardinal.sum (fun i : I => Cardinal.mk (t i).complex.Cells) := by
  exact @HomotopicalAlgebra.EffectiveCellularUnion.union_cells_cardinal_le
    C _ _ κ _ _ d O _ _ _ _ X Y f c I t _
    (h.effectiveCofibrations)

end HomotopicalAlgebra.CellularUnion
