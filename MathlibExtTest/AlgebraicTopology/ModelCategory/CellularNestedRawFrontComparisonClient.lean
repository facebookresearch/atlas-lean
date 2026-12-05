/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.ModelCategory.CellularNestedRawFrontComparison

open CategoryTheory Limits HomotopicalAlgebra
open EffectiveCellularSubcomplexContainment CellularNestedAbsoluteRawSupport
open CellularNestedRawFrontComparison RawCellularSubcomplexFrontComplex

universe u v w

noncomputable section
set_option autoImplicit false

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData C κ) (hCell : CellularSource d)
  {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {X Y : C} {f : X ⟶ Y}
  (c : RelativeCellComplex.{w} (fun _ : O => d.I.homFamily) f)
  (s t : CellularSubcomplex c) (hst : SupportLE d c s t)
  {D : C} (k : s.endpoint ⟶ D)

example (z : (smallFront d hCell c s t hst k).Cells) :
    let E := cellEmbedding d hCell c s t hst k
    z.i = (E z).i ∧ z.ι ≫ CellularNestedRawFrontComparison.comparison d hCell c s t hst k =
      eqToHom (congrArg (fun i : d.I.toSet => i.1.right)
        (cellEmbedding_label d hCell c s t hst k z)) ≫ (E z).ι :=
  ⟨cellEmbedding_label d hCell c s t hst k z, cellEmbedding_cell d hCell c s t hst k z⟩

example (z : (largeFront d hCell c s k).Cells) :
    z ∈ Set.range (cellEmbedding d hCell c s t hst k) ↔
      rawEmbedding d c s hCell.effectiveCofibrations k z ∈ t.support :=
  cellEmbedding_range d hCell c s t hst k z

example :
    let m := CellularNestedRawFrontComparison.a d hCell c s t hst
    let q := CellularNestedRawFrontComparison.comparison d hCell c s t hst k
    pushout.inl m k ≫ q = t.inclusion ≫ pushout.inl s.inclusion k ∧
      pushout.inr m k ≫ q = pushout.inr s.inclusion k ∧
      IsPushout (pushout.inl m k) t.inclusion q (pushout.inl s.inclusion k) :=
  ⟨comparison_inl d hCell c s t hst k, comparison_inr d hCell c s t hst k,
    comparison_isPushout d hCell c s t hst k⟩
