/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.ModelCategory.CellularNestedRawFrontSubcomplex

open CategoryTheory Limits HomotopicalAlgebra
open EffectiveCellularSubcomplexContainment (SupportLE)
open CellularNestedRawFrontComparison (smallFront largeFront)
open CellularNestedRawFrontStages CellularNestedRawFrontSubcomplex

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


example (j : O) (hj : ¬ IsMax j) (x : ((smallFront d hCell c s t hst k).attachCells j hj).ι) :
    let S := selectedFront d hCell c s t hst k
    S.complex = smallFront d hCell c s t hst k ∧
      S.inclusion = CellularNestedRawFrontComparison.comparison d hCell c s t hst k ∧
      S.cellIndex j hj x = stageIndex d hCell c s t hst k j hj x ∧
      (S.complex.attachCells j hj).cell x ≫ S.comparison.app (Order.succ j) =
        eqToHom (congrArg (fun p : d.I.toSet => p.1.right) (S.label_eq j hj x)) ≫
          ((largeFront d hCell c s k).attachCells j hj).cell (S.cellIndex j hj x) :=
  ⟨rfl, rfl, rfl, (selectedFront d hCell c s t hst k).cell_eq j hj x⟩

example (z : (largeFront d hCell c s k).Cells) :
    z ∈ (selectedFront d hCell c s t hst k).support ↔
      RawCellularSubcomplexFrontComplex.rawEmbedding d c s hCell.effectiveCofibrations k z ∈
        t.support :=
  selectedFront_support d hCell c s t hst k z
