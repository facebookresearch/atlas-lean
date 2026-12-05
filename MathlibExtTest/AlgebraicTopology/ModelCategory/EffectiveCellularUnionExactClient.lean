/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.ModelCategory.EffectiveCellularUnion

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty HomotopicalAlgebra
open HomotopicalAlgebra.EffectiveCellularUnion

universe w u v

variable {C : Type u} [Category.{v} C] [ModelCategory C] [HasColimitsOfSize.{w, w} C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  {d : CofibrantGenerationData C κ} (h : EffectiveCofibrations C)
  {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {X Y : C} {f : X ⟶ Y}
  {c : RelativeCellComplex.{w} (fun _ : O => d.I.homFamily) f}
  {I : Type w} (t : I → CellularSubcomplex c)

example : (unionSubcomplex t h).support = ⋃ i : I, (t i).support := union_support t h

example (i : I) : inclusion t i none ≫ (unionSubcomplex t h).inclusion = (t i).inclusion :=
  inclusion_comparison t i none

example : Cardinal.mk (unionSubcomplex t h).complex.Cells ≤
    Cardinal.sum (fun i : I => Cardinal.mk (t i).complex.Cells) :=
  union_cells_cardinal_le t h
