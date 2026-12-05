/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.CellularNestedRawFrontStages
public import MathlibExt.CategoryTheory.Limits.OriginalWithTopComparison

/-!
# Comparing the actual endpoint completions of two nested raw fronts

The old components are the original same-completion stage comparison. At
the added top the component is the original map of the two pushouts. No
suffix or other endpoint choice enters this construction.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits
open TransfiniteCompositionOfShape.OriginalWithTop (diagram)

namespace HomotopicalAlgebra.CellularNestedCompletedFrontDiagrams

open CellularNestedRawFrontComparison (T smallFront largeFront a)
open CellularNestedRawFrontStages (comparisonNat comparisonNat_endpoint comparisonNat_bot)
open EffectiveCellularSubcomplexContainment (SupportLE)

universe u v w

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData C κ) (hCell : CellularSource d)
  {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {X Y : C} {f : X ⟶ Y}
  (c : RelativeCellComplex.{w} (fun _ : O => d.I.homFamily) f)
  (s t : CellularSubcomplex c) (hst : SupportLE d c s t)
  {D : C} (k : s.endpoint ⟶ D)

/-- The literal supplied small cocone, with the original nested pushout point. -/
abbrev smallCocone :=
  Cocone.mk (pushout (a d hCell c s t hst) k) (smallFront d hCell c s t hst k).incl

/-- The literal supplied large cocone, with the original ambient pushout point. -/
abbrev largeCocone := Cocone.mk (pushout s.inclusion k) (largeFront d hCell c s k).incl

local notation "q" => CellularNestedRawFrontComparison.comparison d hCell c s t hst k

/-- Extend the same original stage comparison by the actual nested pushout map. -/
def compare : diagram (smallCocone d hCell c s t hst k) ⟶
    diagram (largeCocone d hCell c s k) :=
  TransfiniteCompositionOfShape.OriginalWithTop.comparison
    (smallCocone d hCell c s t hst k) (largeCocone d hCell c s k)
    (comparisonNat d hCell c s t hst k) q (comparisonNat_endpoint d hCell c s t hst k)

/-- Every old component is the literal original stage map. -/
theorem compare_old (j : O) : (compare d hCell c s t hst k).app (j : WithTop O) =
    (comparisonNat d hCell c s t hst k).app j := rfl

/-- The added component is the actual chosen comparison of the two pushouts. -/
theorem compare_top : (compare d hCell c s t hst k).app ⊤ = q := rfl

/-- At the old bottom the comparison keeps the same original common-root map. -/
theorem compare_bottom :
    (smallFront d hCell c s t hst k).isoBot.inv ≫
      (compare d hCell c s t hst k).app (⊥ : WithTop O) =
        (largeFront d hCell c s k).isoBot.inv :=
  comparisonNat_bot d hCell c s t hst k

/-- On the added raw-side leg keep the actual chosen larger seed inclusion. -/
theorem compare_top_inl :
    pushout.inl (a d hCell c s t hst) k ≫ (compare d hCell c s t hst k).app ⊤ =
      t.inclusion ≫ pushout.inl s.inclusion k :=
  CellularNestedRawFrontComparison.comparison_inl d hCell c s t hst k

/-- On the added completion-side leg keep the original injection from `D`. -/
theorem compare_top_inr :
    pushout.inr (a d hCell c s t hst) k ≫ (compare d hCell c s t hst k).app ⊤ =
      pushout.inr s.inclusion k :=
  CellularNestedRawFrontComparison.comparison_inr d hCell c s t hst k

end HomotopicalAlgebra.CellularNestedCompletedFrontDiagrams
