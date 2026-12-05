/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.ModelCategory.CellularNestedRawFrontStages

open CategoryTheory Limits HomotopicalAlgebra
open EffectiveCellularSubcomplexContainment (SupportLE)
open CellularNestedRawFrontComparison (smallFront largeFront)
open CellularNestedRawFrontStages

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

example (i j : O) (u : i ⟶ j) :
    let S := smallFront d hCell c s t hst k
    let L := largeFront d hCell c s k
    let γ := comparisonNat d hCell c s t hst k
    let q := CellularNestedRawFrontComparison.comparison d hCell c s t hst k
    S.F.map u ≫ γ.app j = γ.app i ≫ L.F.map u ∧
      S.isoBot.inv ≫ γ.app ⊥ = L.isoBot.inv ∧
      S.incl.app j ≫ q = γ.app j ≫ L.incl.app j :=
  ⟨(comparisonNat d hCell c s t hst k).naturality u,
    comparisonNat_bot d hCell c s t hst k, comparisonNat_endpoint d hCell c s t hst k j⟩
