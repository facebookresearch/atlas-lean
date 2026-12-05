/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.CellularNestedPrependedPrefixDiagrams

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits CategoryTheory.SmallObject CellularNormalization
open HomotopicalAlgebra CellularNestedPrependedPrefixDiagrams
open CellularNestedRawFrontComparison (a smallFront largeFront)
open CellularOriginalClosedPrefixDiagram (prefixDiagram_eq)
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
  {JS JL : Type w} [LinearOrder JS] [OrderBot JS] [SuccOrder JS] [WellFoundedLT JS]
  [LinearOrder JL] [OrderBot JL] [SuccOrder JL] [WellFoundedLT JL]
  (KS : JS → OriginalInnerShape.{w}) (KL : JL → OriginalInnerShape.{w})
  {ZS ZL : C} {eS : pushout (a d hCell c s t hst) k ⟶ ZS} {eL : pushout s.inclusion k ⟶ ZL}
  (suffixS : TransfiniteCompositionOfShape JS eS) (suffixL : TransfiniteCompositionOfShape JL eL)
  (tailS : ∀ j : JS, RelativeCellComplex.{w} (fun _ : (KS j).carrier => d.I.homFamily)
    (suffixS.F.map (homOfLE (Order.le_succ j))))
  (tailL : ∀ j : JL, RelativeCellComplex.{w} (fun _ : (KL j).carrier => d.I.homFamily)
    (suffixL.F.map (homOfLE (Order.le_succ j))))
  (emptySource emptyTarget : Cofan (fun i : PEmpty.{w + 1} => (i.elim : C)))
  (hSource : IsColimit emptySource) (hTarget : IsColimit emptyTarget)

local notation "smallRaw" => smallFront d hCell c s t hst k
local notation "largeRaw" => largeFront d hCell c s k
local notation "α" => eqToHom (prefixDiagram_eq KS d smallRaw suffixS tailS
  emptySource emptyTarget hSource hTarget)
local notation "β" => eqToHom (prefixDiagram_eq KL d largeRaw suffixL tailL
  emptySource emptyTarget hSource hTarget)
local notation "χS" => CellularOriginalPrependedClosedPrefix.chart d KS smallRaw suffixS tailS
  emptySource emptyTarget hSource hTarget
local notation "χL" => CellularOriginalPrependedClosedPrefix.chart d KL largeRaw suffixL tailL
  emptySource emptyTarget hSource hTarget
local notation "δ" => reindexedCompare d hCell c s t hst k KS KL
  suffixS suffixL tailS tailL emptySource emptyTarget hSource hTarget

/-- The chart at the added vertex uses the original comparison of the two pushouts. -/
public theorem nested_prepended_prefix_cutoff :
    (δ).app ⊤ ≫ (χL).hom = (χS).hom ≫
      CellularNestedRawFrontComparison.comparison d hCell c s t hst k :=
  reindexedCompare_top d hCell c s t hst k KS KL suffixS suffixL tailS tailL
    emptySource emptyTarget hSource hTarget

example (j : O) :
    (δ).app (j : WithTop O) ≫ (β).app (j : WithTop O) =
      (α).app (j : WithTop O) ≫
        (CellularNestedRawFrontStages.comparisonNat d hCell c s t hst k).app j :=
  reindexedCompare_app d hCell c s t hst k KS KL suffixS suffixL tailS tailL
    emptySource emptyTarget hSource hTarget (j : WithTop O)

example :
    pushout.inr (a d hCell c s t hst) k ≫ (χS).inv ≫ (δ).app ⊤ ≫ (χL).hom =
      pushout.inr s.inclusion k := by
  let inRight : D ⟶ pushout (a d hCell c s t hst) k := pushout.inr _ _
  let comparison := CellularNestedRawFrontComparison.comparison d hCell c s t hst k
  have hTop := nested_prepended_prefix_cutoff d hCell c s t hst k KS KL
    suffixS suffixL tailS tailL emptySource emptyTarget hSource hTarget
  calc
    _ = inRight ≫ (χS).inv ≫ (χS).hom ≫ comparison :=
      congrArg (fun map => inRight ≫ (χS).inv ≫ map) hTop
    _ = inRight ≫ comparison := congrArg (fun map => inRight ≫ map)
      ((Category.assoc (χS).inv (χS).hom comparison).symm.trans
        ((congrArg (fun map => map ≫ comparison) (χS).inv_hom_id).trans (Category.id_comp _)))
    _ = _ := CellularNestedRawFrontComparison.comparison_inr d hCell c s t hst k
