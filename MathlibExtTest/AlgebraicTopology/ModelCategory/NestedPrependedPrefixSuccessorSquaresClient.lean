/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.CellularNestedPrependedPrefixSuccessorSquares



noncomputable section
set_option autoImplicit false

open CategoryTheory Limits
open CategoryTheory.SmallObject CellularNormalization
open OriginalSuccessorReindexing (step)

namespace HomotopicalAlgebra.CellularNestedPrependedPrefixSuccessorSquares

open CellularOriginalPrependedCutoffCells (rawComplete)
open CellularOriginalClosedPrefixAttachments (prefixAttachment prefixSuccessorStepIso)
open CellularNestedRawFrontComparison (a smallFront largeFront)
open CellularNestedPrependedPrefixDiagrams (reindexedCompare)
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
  (emptySource emptyTarget : Cofan (fun i : PEmpty.{w + 1} => (i.elim : C)))
  (hSource : IsColimit emptySource) (hTarget : IsColimit emptyTarget)

local notation "smallRaw" => smallFront d hCell c s t hst k
local notation "largeRaw" => largeFront d hCell c s k
local notation "CS" => rawComplete d.I smallRaw emptySource emptyTarget hSource hTarget
local notation "CL" => rawComplete d.I largeRaw emptySource emptyTarget hSource hTarget
local notation "Δ" => CellularNestedCompletedFrontDiagrams.compare d hCell c s t hst k

variable {JS JL : Type w} [LinearOrder JS] [OrderBot JS] [SuccOrder JS] [WellFoundedLT JS]
  [LinearOrder JL] [OrderBot JL] [SuccOrder JL] [WellFoundedLT JL]
  (KS : JS → OriginalInnerShape.{w}) (KL : JL → OriginalInnerShape.{w})
  {ZS ZL : C} {eS : pushout (a d hCell c s t hst) k ⟶ ZS} {eL : pushout s.inclusion k ⟶ ZL}
  (suffixS : TransfiniteCompositionOfShape JS eS) (suffixL : TransfiniteCompositionOfShape JL eL)
  (tailS : ∀ j : JS, RelativeCellComplex.{w} (fun _ : (KS j).carrier => d.I.homFamily)
    (suffixS.F.map (homOfLE (Order.le_succ j))))
  (tailL : ∀ j : JL, RelativeCellComplex.{w} (fun _ : (KL j).carrier => d.I.homFamily)
    (suffixL.F.map (homOfLE (Order.le_succ j))))
  (j : WithTop O) (hj : ¬ IsMax j)

local notation "PS" => prefixAttachment d KS smallRaw suffixS tailS
  emptySource emptyTarget hSource hTarget j hj
local notation "PL" => prefixAttachment d KL largeRaw suffixL tailL
  emptySource emptyTarget hSource hTarget j hj
local notation "αS" => prefixSuccessorStepIso d KS smallRaw suffixS tailS
  emptySource emptyTarget hSource hTarget j
local notation "αL" => prefixSuccessorStepIso d KL largeRaw suffixL tailL
  emptySource emptyTarget hSource hTarget j
local notation "δ" => reindexedCompare d hCell c s t hst k KS KL suffixS suffixL tailS tailL
  emptySource emptyTarget hSource hTarget


local notation "σ" => prefixStageSquare d hCell c s t hst k emptySource emptyTarget hSource hTarget
  KS KL suffixS suffixL tailS tailL j hj

/-- The actual prefix square retains both charted components of the original comparison. -/
public theorem original_nested_prefix_successor_components :
    (σ).left = (δ).app j ∧
      (σ).right ≫ (αL).hom.right = (αS).hom.right ≫ (Δ).app (Order.succ j) :=
  ⟨prefixStageSquare_source d hCell c s t hst k emptySource emptyTarget hSource hTarget
      KS KL suffixS suffixL tailS tailL j hj,
    prefixStageSquare_target d hCell c s t hst k emptySource emptyTarget hSource hTarget
      KS KL suffixS suffixL tailS tailL j hj⟩

example : (δ).app j ≫ (attachingArrow PL).hom = (attachingArrow PS).hom ≫ (σ).right := by
  exact (congrArg (fun m => m ≫ (attachingArrow PL).hom)
    (original_nested_prefix_successor_components d hCell c s t hst k
      emptySource emptyTarget hSource hTarget KS KL suffixS suffixL tailS tailL j hj).1.symm).trans
    (σ).w

example (i : O) (maximum : IsMax i) :
    let old : WithTop O := i
    let notMax := TransfiniteCompositionOfShape.OriginalWithTop.old_notMax i
    let stage := prefixStageSquare d hCell c s t hst k emptySource emptyTarget hSource hTarget
      KS KL suffixS suffixL tailS tailL old notMax
    let leftChart := prefixSuccessorStepIso d KS smallRaw suffixS tailS
      emptySource emptyTarget hSource hTarget old
    let rightChart := prefixSuccessorStepIso d KL largeRaw suffixL tailL
      emptySource emptyTarget hSource hTarget old
    let move : Order.succ old ⟶ (⊤ : WithTop O) := eqToHom (WithTop.succ_coe_of_isMax maximum)
    (stage.right ≫ rightChart.hom.right) ≫ (CL).F.map move =
      leftChart.hom.right ≫ (CS).F.map move ≫
        CellularNestedRawFrontComparison.comparison d hCell c s t hst k := by
  dsimp only
  let move : Order.succ (i : WithTop O) ⟶ (⊤ : WithTop O) :=
    eqToHom (WithTop.succ_coe_of_isMax maximum)
  let leftChart := prefixSuccessorStepIso d KS smallRaw suffixS tailS
    emptySource emptyTarget hSource hTarget (i : WithTop O)
  have chart := prefixStageSquare_target d hCell c s t hst k emptySource emptyTarget hSource hTarget
    KS KL suffixS suffixL tailS tailL (i : WithTop O)
    (TransfiniteCompositionOfShape.OriginalWithTop.old_notMax i)
  have nat := (Δ).naturality move
  exact (congrArg (fun m => m ≫ (CL).F.map move) chart).trans
    ((Category.assoc _ _ _).trans
      ((congrArg (fun m => leftChart.hom.right ≫ m) nat.symm).trans
        (congrArg (fun m => leftChart.hom.right ≫ (CS).F.map move ≫ m)
          (CellularNestedCompletedFrontDiagrams.compare_top d hCell c s t hst k))))

end HomotopicalAlgebra.CellularNestedPrependedPrefixSuccessorSquares
