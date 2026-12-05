/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.CellularNestedPrependedPrefixDiagrams
public import MathlibExt.CategoryTheory.Limits.OriginalWithTopStrictComparison

/-!
# Strict predecessor cocones of two nested named closed prefixes

A strict predecessor diagram ends just before its designated stage. At an
old limit its colimit is inherited from the original raw front. At the
added top its colimit is the original raw endpoint cocone, rather than the
whole completed diagram's terminal colimit.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits
open CategoryTheory.SmallObject CellularNormalization OriginalFrontPrependCellular
open TransfiniteCompositionOfShape.OriginalWithTop
  (reindexedStrictOld reindexedStrictTop strictComparison strictComparison_desc)

namespace HomotopicalAlgebra.CellularNestedPrependedPrefixDiagrams

open CellularOriginalClosedPrefixDiagram (prefixDiagram prefixDiagram_eq)
open EffectiveCellularSubcomplexContainment (SupportLE)
open CellularNestedRawFrontComparison (a smallFront largeFront)
open CellularNestedCompletedFrontDiagrams (smallCocone largeCocone)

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
local notation "hS" => prefixDiagram_eq KS d smallRaw suffixS tailS
  emptySource emptyTarget hSource hTarget
local notation "hL" => prefixDiagram_eq KL d largeRaw suffixL tailL
  emptySource emptyTarget hSource hTarget
local notation "δ" => reindexedCompare d hCell c s t hst k KS KL
  suffixS suffixL tailS tailL emptySource emptyTarget hSource hTarget

/-- At an old limit, both strict colimits are the actual respective raw-front colimits. -/
def oldStrictColimits (j : O) (hj : Order.IsSuccLimit j) :
    IsColimit ((Set.principalSegIio (j : WithTop O)).cocone DS) ×
      IsColimit ((Set.principalSegIio (j : WithTop O)).cocone DL) :=
  letI : (smallRaw).F.IsWellOrderContinuous := (smallRaw).isWellOrderContinuous
  letI : (largeRaw).F.IsWellOrderContinuous := (largeRaw).isWellOrderContinuous
  ⟨reindexedStrictOld (smallCocone d hCell c s t hst k) hS j
    ((smallRaw).F.isColimitOfIsWellOrderContinuous j hj),
   reindexedStrictOld (largeCocone d hCell c s k) hL j
    ((largeRaw).F.isColimitOfIsWellOrderContinuous j hj)⟩

/-- At the added top, both strict colimits use the original endpoint cocones. -/
def topStrictColimits :
    IsColimit ((Set.principalSegIio (⊤ : WithTop O)).cocone DS) ×
      IsColimit ((Set.principalSegIio (⊤ : WithTop O)).cocone DL) :=
  ⟨reindexedStrictTop (smallCocone d hCell c s t hst k) hS (smallRaw).isColimit,
   reindexedStrictTop (largeCocone d hCell c s k) hL (largeRaw).isColimit⟩

/-- At each strict predecessor interval the original prefix comparison is a cocone map. -/
def strictCompare (j : WithTop O) :
    (Set.principalSegIio j).cocone DS ⟶
      (Cocone.precompose (Functor.whiskerLeft (Set.principalSegIio j).monotone.functor δ)).obj
        ((Set.principalSegIio j).cocone DL) :=
  strictComparison δ j

/-- The comparison is the descender on the old strict predecessor diagram. -/
theorem oldStrictComparison_desc (j : O) (hj : Order.IsSuccLimit j) :
    (oldStrictColimits d hCell c s t hst k KS KL suffixS suffixL tailS tailL
      emptySource emptyTarget hSource hTarget j hj).1.desc
        ((Cocone.precompose (Functor.whiskerLeft
          (Set.principalSegIio (j : WithTop O)).monotone.functor δ)).obj
            ((Set.principalSegIio (j : WithTop O)).cocone DL)) = (δ).app (j : WithTop O) :=
  strictComparison_desc δ (j : WithTop O) _

/-- The comparison is the descender on the added top's strict predecessor diagram. -/
theorem topStrictComparison_desc :
    (topStrictColimits d hCell c s t hst k KS KL suffixS suffixL tailS tailL
      emptySource emptyTarget hSource hTarget).1.desc
        ((Cocone.precompose (Functor.whiskerLeft
          (Set.principalSegIio (⊤ : WithTop O)).monotone.functor δ)).obj
            ((Set.principalSegIio (⊤ : WithTop O)).cocone DL)) = (δ).app ⊤ :=
  strictComparison_desc δ ⊤ _

end HomotopicalAlgebra.CellularNestedPrependedPrefixDiagrams
