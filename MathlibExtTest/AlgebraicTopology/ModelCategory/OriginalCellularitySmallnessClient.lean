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

section CompactnessDrivesSmallness

open Opposite

noncomputable section

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  {d : CofibrantGenerationData C κ} (h : CellularSource d)
  {W : C} {γ : Cardinal.{w}} (μ : Cardinal.{w}) [Fact μ.IsRegular] [OrderBot μ.ord.ToType]
  (F : μ.ord.ToType ⥤ C) [F.IsWellOrderContinuous] (s : Cocone F) (hs : IsColimit s)

-- Use the supplied original histories, not the assumed smallness of J-domains.
example (hW : IsCellularCompactAt.{w} d.I W γ) (hγ : γ < μ)
    (K : μ.ord.ToType → Type w) [∀ j, LinearOrder (K j)] [∀ j, OrderBot (K j)]
    [∀ j, SuccOrder (K j)] [∀ j, WellFoundedLT (K j)]
    (c : ∀ j, RelativeCellComplex.{w} (fun _ : K j => d.I.homFamily)
      (F.map (homOfLE (Order.le_succ j))))
    (s₀ t₀ : Cofan (fun i : PEmpty.{w + 1} => (i.elim : C)))
    (hs₀ : IsColimit s₀) (ht₀ : IsColimit t₀) :
    IsColimit ((coyoneda.obj (op W)).mapCocone s) :=
  mappedOriginalHistoriesOfCompact h hW μ hγ F s hs K c s₀ t₀ hs₀ ht₀

-- The derived compactness bound supplies the preservation instance for this same cocone.
example [IsCofibrant W] (hμ : cofibrantCompactBound h W < μ)
    (hF : ∀ j : μ.ord.ToType, ¬ IsMax j →
      SmallObject.relativeCellMaps.{w} d.I (F.map (homOfLE (Order.le_succ j)))) :
    IsColimit ((coyoneda.obj (op W)).mapCocone s) := by
  let _ : PreservesColimit F (coyoneda.obj (op W)) :=
    preserves_original_chain_of_compact h (cofibrant_compactAt h W) μ hμ F hF
  exact isColimitOfPreserves (coyoneda.obj (op W)) hs

-- The coherent retract comparison also keeps the given cocone for full cofibration chains.
example (hW : IsCellularCompactAt.{w} d.I W γ) (hγ : γ < μ)
    (hF : ∀ j : μ.ord.ToType, ¬ IsMax j →
      cofibrations C (F.map (homOfLE (Order.le_succ j)))) :
    IsColimit ((coyoneda.obj (op W)).mapCocone s) :=
  mappedOriginalCofibrationCoconeOfCompact h hW μ hγ F hF s hs

end

end CompactnessDrivesSmallness
