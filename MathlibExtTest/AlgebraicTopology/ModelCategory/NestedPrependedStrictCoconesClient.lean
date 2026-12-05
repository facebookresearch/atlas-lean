/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.CellularNestedPrependedStrictCocones

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits CategoryTheory.SmallObject CellularNormalization
open HomotopicalAlgebra CellularNestedPrependedPrefixDiagrams
open CellularNestedRawFrontComparison (a smallFront largeFront)
open CellularOriginalClosedPrefixDiagram (prefixDiagram prefixDiagram_eq)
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
local notation "DS" => prefixDiagram KS d smallRaw suffixS tailS
  emptySource emptyTarget hSource hTarget
local notation "DL" => prefixDiagram KL d largeRaw suffixL tailL
  emptySource emptyTarget hSource hTarget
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
local notation "newTop" => (⊤ : WithTop O)

/-- The actual strict top descender reads back to the original nested pushout map. -/
public theorem nested_strict_top_desc_original :
    (topStrictColimits d hCell c s t hst k KS KL suffixS suffixL tailS tailL
      emptySource emptyTarget hSource hTarget).1.desc
        ((Cocone.precompose
          (Functor.whiskerLeft (Set.principalSegIio newTop).monotone.functor δ)).obj
            ((Set.principalSegIio newTop).cocone DL)) ≫ (χL).hom =
        (χS).hom ≫ CellularNestedRawFrontComparison.comparison d hCell c s t hst k :=
  (congrArg (fun m => m ≫ (χL).hom)
    (topStrictComparison_desc d hCell c s t hst k KS KL suffixS suffixL tailS tailL
      emptySource emptyTarget hSource hTarget)).trans
    (reindexedCompare_top d hCell c s t hst k KS KL suffixS suffixL tailS tailL
      emptySource emptyTarget hSource hTarget)

example (j : O) (hj : Order.IsSuccLimit j) :
    (oldStrictColimits d hCell c s t hst k KS KL suffixS suffixL tailS tailL
      emptySource emptyTarget hSource hTarget j hj).1.desc
        ((Cocone.precompose (Functor.whiskerLeft
          (Set.principalSegIio (j : WithTop O)).monotone.functor δ)).obj
            ((Set.principalSegIio (j : WithTop O)).cocone DL)) ≫
        (β).app (j : WithTop O) =
      (α).app (j : WithTop O) ≫
        (CellularNestedRawFrontStages.comparisonNat d hCell c s t hst k).app j :=
  (congrArg (fun m => m ≫ (β).app (j : WithTop O))
    (oldStrictComparison_desc d hCell c s t hst k KS KL suffixS suffixL tailS tailL
      emptySource emptyTarget hSource hTarget j hj)).trans
    (reindexedCompare_app d hCell c s t hst k KS KL suffixS suffixL tailS tailL
      emptySource emptyTarget hSource hTarget (j : WithTop O))

example (j : WithTop O) (i : Set.Iio j) :
    (DS).map (homOfLE i.2.le : i.1 ⟶ j) ≫ (δ).app j =
      (δ).app i.1 ≫ (DL).map (homOfLE i.2.le : i.1 ⟶ j) :=
  (strictCompare d hCell c s t hst k KS KL suffixS suffixL tailS tailL
    emptySource emptyTarget hSource hTarget j).w i
