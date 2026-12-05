/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.CellularNestedPrependedPrefixCofanMaps
public import MathlibExt.AlgebraicTopology.ModelCategory.CellularNestedPrependedPrefixSuccessorSquares
public import MathlibExt.AlgebraicTopology.ModelCategory.CellularOriginalClosedPrefixCellChart
public import MathlibExt.AlgebraicTopology.ModelCategory.OriginalAttachmentCellSquareTransport

/-!
# Attaching legs of the two named nested closed prefixes

The original selected index couples the two cofan maps with the actual
successor square. The characteristic map comparison uses both target
charts; the source attaching square uses the monicity of the original
target successor, not monicity of a suffix or final endpoint map.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits
open CategoryTheory.SmallObject CellularNormalization
open TransfiniteCompositionOfShape.OriginalWithTop (old_notMax indexEquiv)

namespace HomotopicalAlgebra.CellularNestedPrependedPrefixCofanMaps

open CellularOriginalClosedPrefixAttachments (prefixAttachment prefixAttachment_sameCofans)
open CellularNestedRawFrontComparison (a smallFront largeFront)
open CellularNestedCompletedFrontDiagrams (completedStageIndex completedStageLabel)
open EffectiveCellularSubcomplexContainment (SupportLE)
open AttachCells.OriginalCofanComparison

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
  (j : O) (hj : ¬ IsMax j)

local notation "smallRaw" => smallFront d hCell c s t hst k
local notation "largeRaw" => largeFront d hCell c s k
local notation "PS" => prefixAttachment d KS smallRaw suffixS tailS
  emptySource emptyTarget hSource hTarget (j : WithTop O) (old_notMax j)
local notation "PL" => prefixAttachment d KL largeRaw suffixL tailL
  emptySource emptyTarget hSource hTarget (j : WithTop O) (old_notMax j)
local notation "dataS" => prefixAttachment_sameCofans d KS smallRaw suffixS tailS
  emptySource emptyTarget hSource hTarget (j : WithTop O) (old_notMax j)
local notation "dataL" => prefixAttachment_sameCofans d KL largeRaw suffixL tailL
  emptySource emptyTarget hSource hTarget (j : WithTop O) (old_notMax j)
local notation "decodeS" => CellularOriginalClosedPrefixAttachments.SameCofans.indexEquiv dataS
local notation "decodeL" => CellularOriginalClosedPrefixAttachments.SameCofans.indexEquiv dataL
open CellularOriginalPrependedCutoffCells (rawComplete)
open CellularOriginalClosedPrefixAttachments (prefixSuccessorStepIso prefixAttachment_cellReadback)
open CellularOriginalClosedPrefixAttachments.SameCofans (cellSquare_of_charts)
open CellularNestedCompletedFrontDiagrams (compare completedStageCell)
open CellularNestedPrependedPrefixSuccessorSquares
  (attachingArrow prefixStageSquare prefixStageSquare_target)
open CellularNestedRawFrontSubcomplex (stageIndex)
open EffectiveCellularSubcomplexExtension (originalSuccessorMono)

local notation "old" => ((j : O) : WithTop O)
local notation "Csmall" => rawComplete d.I smallRaw emptySource emptyTarget hSource hTarget
local notation "Clarge" => rawComplete d.I largeRaw emptySource emptyTarget hSource hTarget
local notation "CA" => RelativeCellComplex.attachCells Csmall old (old_notMax j)
local notation "CB" => RelativeCellComplex.attachCells Clarge old (old_notMax j)
local notation "eS" => indexEquiv d.I.homFamily smallRaw
  emptySource emptyTarget hSource hTarget j hj
local notation "eL" => indexEquiv d.I.homFamily largeRaw
  emptySource emptyTarget hSource hTarget j hj
local notation "σ" => completedStageIndex d hCell c s t hst k
  emptySource emptyTarget hSource hTarget j hj
local notation "oldIndex" => stageIndex d hCell c s t hst k j hj
local notation "Δ" => compare d hCell c s t hst k
local notation "αS" => prefixSuccessorStepIso d KS smallRaw suffixS tailS
  emptySource emptyTarget hSource hTarget old
local notation "αL" => prefixSuccessorStepIso d KL largeRaw suffixL tailL
  emptySource emptyTarget hSource hTarget old
local notation "sq" => prefixStageSquare d hCell c s t hst k emptySource emptyTarget hSource hTarget
  KS KL suffixS suffixL tailS tailL old (old_notMax j)
local notation "index" => prefixIndex d hCell c s t hst k KS KL suffixS suffixL tailS tailL
  emptySource emptyTarget hSource hTarget j hj
local notation "labels" => prefixIndex_label d hCell c s t hst k KS KL suffixS suffixL tailS tailL
  emptySource emptyTarget hSource hTarget j hj
local notation "μ₁" => sourceComparison d hCell c s t hst k KS KL suffixS suffixL tailS tailL
  emptySource emptyTarget hSource hTarget j hj
local notation "μ₂" => targetComparison d hCell c s t hst k KS KL suffixS suffixL tailS tailL
  emptySource emptyTarget hSource hTarget j hj

private theorem fullCompletedLabel (i : (CA).ι) : (CA).π i = (CB).π ((σ) i) :=
  (congrArg (CA).π ((eS).symm_apply_apply i).symm).trans
    (completedStageLabel d hCell c s t hst k emptySource emptyTarget hSource hTarget j hj ((eS) i))

local notation "completedLabel" => fullCompletedLabel d hCell c s t hst k
  emptySource emptyTarget hSource hTarget j hj

private theorem fullCompletedCell (i : (CA).ι) :
    (CA).cell i ≫ (Δ).app (Order.succ old) =
      eqToHom (congrArg (fun z : d.I.toSet => z.1.right) (completedLabel i)) ≫
        (CB).cell ((σ) i) := by
  obtain ⟨x, rfl⟩ := (eS).symm.surjective i
  let original := completedStageCell d hCell c s t hst k emptySource emptyTarget hSource hTarget
    j hj x
  have toLarge : (σ) ((eS).symm x) = (eL).symm (oldIndex x) :=
    congrArg (fun a => (eL).symm (oldIndex a)) ((eS).apply_symm_apply x)
  have transport {v w : (CB).ι} (h : v = w) :
      (CB).cell v = eqToHom (congrArg (fun a => ((CB).π a).1.right) h) ≫ (CB).cell w := by
    cases h
    exact (Category.id_comp _).symm
  have pushCasts :
      eqToHom (congrArg (fun z : d.I.toSet => z.1.right) (completedLabel ((eS).symm x))) ≫
        eqToHom (congrArg (fun a => ((CB).π a).1.right) toLarge) =
      eqToHom (congrArg (fun z : d.I.toSet => z.1.right)
        (completedStageLabel d hCell c s t hst k emptySource emptyTarget hSource hTarget j hj x)) :=
    eqToHom_trans _ _
  exact original.trans ((congrArg (fun m => m ≫ (CB).cell ((eL).symm (oldIndex x)))
    pushCasts.symm).trans ((Category.assoc _ _ _).trans
      (congrArg (fun m => eqToHom (congrArg (fun z : d.I.toSet => z.1.right)
        (completedLabel ((eS).symm x))) ≫ m) (transport toLarge).symm)))

/-- The actual prefix successor square compares the original characteristic maps. -/
theorem prefixCharacteristic_square (i : (PS).ι) :
    (PS).cell i ≫ (sq).right =
      eqToHom (congrArg (fun z : d.I.toSet => z.1.right) (labels i)) ≫ (PL).cell ((index) i) := by
  let targetIso := Arrow.rightFunc.mapIso (αL)
  have smallCells := prefixAttachment_cellReadback d KS smallRaw suffixS tailS
    emptySource emptyTarget hSource hTarget old (old_notMax j)
  have largeCells := prefixAttachment_cellReadback d KL largeRaw suffixL tailL
    emptySource emptyTarget hSource hTarget old (old_notMax j)
  have read := prefixIndex_readback d hCell c s t hst k KS KL suffixS suffixL tailS tailL
    emptySource emptyTarget hSource hTarget j hj i
  have chartSquare := prefixStageSquare_target d hCell c s t hst k
    emptySource emptyTarget hSource hTarget KS KL suffixS suffixL tailS tailL old (old_notMax j)
  exact cellSquare_of_charts dataS dataL (αS).hom.right targetIso smallCells largeCells
    (sq).right ((Δ).app (Order.succ old)) chartSquare i ((index) i) ((σ) ((decodeS) i)) read.symm
    (labels i) (completedLabel ((decodeS) i))
    (fullCompletedCell d hCell c s t hst k emptySource emptyTarget hSource hTarget j hj
      ((decodeS) i))

/-- The actual target cofan map commutes with the reindexed successor-stage map. -/
theorem prefixTargetAttachment_square : (PS).g₂ ≫ (sq).right = μ₂ ≫ (PL).g₂ :=
  targetStage_square PS PL index labels (sq).right
    (prefixCharacteristic_square d hCell c s t hst k KS KL suffixS suffixL tailS tailL
      emptySource emptyTarget hSource hTarget j hj)

/-- The actual source cofan map commutes with the reindexed source-stage map. -/
theorem prefixSourceAttachment_square : (PS).g₁ ≫ (sq).left = μ₁ ≫ (PL).g₁ := by
  have original : Mono (OriginalSuccessorReindexing.step (Clarge).F old) :=
    originalSuccessorMono d Clarge hCell.effectiveCofibrations old (old_notMax j)
  have mono : Mono (attachingArrow PL).hom :=
    (MorphismProperty.monomorphisms C).arrow_mk_iso_iff (αL) |>.2 original
  exact @sourceStage_of_mono C _ d.I.toSet _ _ d.I.homFamily _ _ _ _
    (attachingArrow PS).hom (attachingArrow PL).hom PS PL index labels mono
    (sq).left (sq).right (sq).w.symm
    (prefixTargetAttachment_square d hCell c s t hst k KS KL suffixS suffixL tailS tailL
      emptySource emptyTarget hSource hTarget j hj)

end HomotopicalAlgebra.CellularNestedPrependedPrefixCofanMaps
