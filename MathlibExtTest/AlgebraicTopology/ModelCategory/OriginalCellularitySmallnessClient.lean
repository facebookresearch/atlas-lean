/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.ModelCategory.CellularLocalizationSmallness

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty HomotopicalAlgebra
open HomotopicalAlgebra.CellularLocalizationSmallness

universe w u v vD

section StageComparisons

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  {d : CofibrantGenerationData C κ} (h : CellularSource d)
  (j : d.J.toSet) (μ : Cardinal.{w}) [Fact μ.IsRegular] [OrderBot μ.ord.ToType]
  (hμ : commonSmallBound h < μ) (F : μ.ord.ToType ⥤ C) [F.IsWellOrderContinuous]
  (hF : ∀ a : μ.ord.ToType, ¬ IsMax a →
      SmallObject.relativeCellMaps.{w} d.I (F.map (homOfLE (Order.le_succ a))))
  (c : Cocone F) (hc : IsColimit c)

example (f : j.1.left ⟶ c.pt) :
    ∃ (a : μ.ord.ToType) (g : j.1.left ⟶ F.obj a), g ≫ c.ι.app a = f :=
  existsOriginalStage h j μ hμ F hF c hc f

example {a b : μ.ord.ToType} (f : j.1.left ⟶ F.obj a) (g : j.1.left ⟶ F.obj b)
    (e : f ≫ c.ι.app a = g ≫ c.ι.app b) :
    ∃ (k : μ.ord.ToType) (s : a ⟶ k) (t : b ⟶ k), f ≫ F.map s = g ≫ F.map t :=
  existsOriginalStageEquality h j μ hμ F hF c hc f g e

end StageComparisons

section ExactBounds

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  {d : CofibrantGenerationData C κ} (h : CellularSource d)

example (X : C) [IsCofibrant X] :
    IsCellularCompactAt.{w} d.I X (cofibrantCompactBound h X) :=
  cofibrant_compactAt h X

example {D : Type w} [Category.{vD} D] (F : D ⥤ C) (s : Cocone F) (hs : IsColimit s)
    (γ : D → Cardinal.{w})
    (hF : ∀ i : D, IsCellularCompactAt.{w} d.I (F.obj i) (γ i)) :
    IsCellularCompactAt.{w} d.I s.pt (Cardinal.sum γ) :=
  colimit_compactAt_bounds h F s hs γ hF

end ExactBounds
