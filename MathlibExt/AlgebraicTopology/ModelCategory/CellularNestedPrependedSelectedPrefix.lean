/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.CellularOriginalClosedPrefixReindexedCells
public import MathlibExt.AlgebraicTopology.ModelCategory.CellularNestedPrependedPrefixInclusion
public import MathlibExt.AlgebraicTopology.ModelCategory.CellularNestedPrependedPrefixAttachmentSquares

/-!
# The selected subcomplex of the original named closed prefixes

On their common completed order the actual smaller closed prefix is a
cellular subcomplex of the larger. The comparison retains the original
root and endpoint legs and uses the same dependent index at each old
attachment. The old maximum has an empty batch, and the added maximum is
not an attachment stage of the prefix.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits
open CategoryTheory.SmallObject CellularNormalization OriginalFrontPrependCellular

namespace HomotopicalAlgebra.CellularNestedPrependedPrefixDiagrams

open CellularOriginalClosedPrefixDiagram (prefixDiagram prefixDiagram_eq prefixDiagram_top_chart)
open CellularOriginalPrependedCutoffCells (history rawCutoff)
open EffectiveCellularSubcomplexExtension (prefixComplex)
open EffectiveCellularSubcomplexContainment (SupportLE)
open CellularNestedRawFrontComparison (a smallFront largeFront)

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
open CellularOriginalClosedPrefixAttachments
  (prefixAttachment prefixSuccessorStepIso reindexedPrefix reindexedPrefix_characteristic
    reindexedPrefix_oldMax_empty)
open CellularNestedPrependedPrefixCofanMaps
  (prefixIndex prefixIndex_label prefixCharacteristic_square)
open CellularNestedPrependedPrefixSuccessorSquares (prefixStageSquare prefixStageSquare_target)
open TransfiniteCompositionOfShape.OriginalWithTop (old_notMax)

local notation "S" => reindexedPrefix d KS smallRaw suffixS tailS
  emptySource emptyTarget hSource hTarget
local notation "L" => reindexedPrefix d KL largeRaw suffixL tailL
  emptySource emptyTarget hSource hTarget
local notation "hS" => prefixDiagram_eq KS d smallRaw suffixS tailS
  emptySource emptyTarget hSource hTarget
local notation "hL" => prefixDiagram_eq KL d largeRaw suffixL tailL
  emptySource emptyTarget hSource hTarget
local notation "δ" => reindexedCompare d hCell c s t hst k KS KL suffixS suffixL tailS tailL
  emptySource emptyTarget hSource hTarget
local notation "Δ" => CellularNestedCompletedFrontDiagrams.compare d hCell c s t hst k
local notation "incl" => prefixInclusion d hCell c s t hst k KS KL suffixS suffixL tailS tailL
  emptySource emptyTarget hSource hTarget
local notation "A" => RelativeCellComplex.attachCells S
local notation "B" => RelativeCellComplex.attachCells L
local notation "idx" => prefixIndex d hCell c s t hst k KS KL suffixS suffixL tailS tailL
  emptySource emptyTarget hSource hTarget
local notation "labels" => prefixIndex_label d hCell c s t hst k KS KL suffixS suffixL tailS tailL
  emptySource emptyTarget hSource hTarget

/-- The original selected characteristic square on the common reindexed successor. -/
theorem reindexedPrefix_cell_old (j : O) (hj : ¬ IsMax j)
    (i : (A (j : WithTop O) (old_notMax j)).ι) :
    (A (j : WithTop O) (old_notMax j)).cell i ≫ (δ).app (Order.succ (j : WithTop O)) =
      eqToHom (congrArg (fun z : d.I.toSet => z.1.right) (labels j hj i)) ≫
        (B (j : WithTop O) (old_notMax j)).cell (idx j hj i) := by
  let old : WithTop O := j
  let next := Order.succ old
  let small := prefixAttachment d KS smallRaw suffixS tailS
    emptySource emptyTarget hSource hTarget old (old_notMax j)
  let large := prefixAttachment d KL largeRaw suffixL tailL
    emptySource emptyTarget hSource hTarget old (old_notMax j)
  let square := prefixStageSquare d hCell c s t hst k emptySource emptyTarget hSource hTarget
    KS KL suffixS suffixL tailS tailL old (old_notMax j)
  let e := (eqToIso hL).app next
  let head := (eqToHom hS).app next
  let smallStep := prefixSuccessorStepIso d KS smallRaw suffixS tailS
    emptySource emptyTarget hSource hTarget old
  let largeStep := prefixSuccessorStepIso d KL largeRaw suffixL tailL
    emptySource emptyTarget hSource hTarget old
  let p := eqToHom (congrArg (fun z : d.I.toSet => z.1.right) (labels j hj i))
  let n := idx j hj i
  let before := (A old (old_notMax j)).cell i
  let after := (B old (old_notMax j)).cell n
  have hSmall : before ≫ head = small.cell i ≫ smallStep.hom.right :=
    reindexedPrefix_characteristic d KS smallRaw suffixS tailS
      emptySource emptyTarget hSource hTarget old (old_notMax j) i
  have hLarge : after ≫ e.hom = large.cell n ≫ largeStep.hom.right :=
    reindexedPrefix_characteristic d KL largeRaw suffixL tailL
      emptySource emptyTarget hSource hTarget old (old_notMax j) n
  have hCompare : (δ).app next ≫ e.hom = head ≫ (Δ).app next :=
    reindexedCompare_app d hCell c s t hst k KS KL suffixS suffixL tailS tailL
      emptySource emptyTarget hSource hTarget next
  have hStage : square.right ≫ largeStep.hom.right = smallStep.hom.right ≫ (Δ).app next :=
    prefixStageSquare_target d hCell c s t hst k emptySource emptyTarget hSource hTarget
      KS KL suffixS suffixL tailS tailL old (old_notMax j)
  have hCellMap : small.cell i ≫ square.right = p ≫ large.cell n :=
    prefixCharacteristic_square d hCell c s t hst k KS KL suffixS suffixL tailS tailL
      emptySource emptyTarget hSource hTarget j hj i
  change before ≫ (δ).app next = p ≫ after
  apply (cancel_mono e.hom).1
  have readLeft : (before ≫ (δ).app next) ≫ e.hom = (small.cell i ≫ square.right) ≫
      largeStep.hom.right :=
    (Category.assoc _ _ _).trans ((congrArg (fun m => before ≫ m) hCompare).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (fun m => m ≫ (Δ).app next) hSmall).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (fun m => small.cell i ≫ m) hStage.symm).trans
              (Category.assoc _ _ _).symm)))))
  have readRight : (p ≫ large.cell n) ≫ largeStep.hom.right = (p ≫ after) ≫ e.hom :=
    (Category.assoc _ _ _).trans ((congrArg (fun m => p ≫ m) hLarge.symm).trans
      (Category.assoc _ _ _).symm)
  exact readLeft.trans ((congrArg (fun m => m ≫ largeStep.hom.right) hCellMap).trans readRight)

/-- The chosen index, generator label and characteristic equation at one prefix stage. -/
structure ChosenPrefixStageSelection (j : WithTop O) (hj : ¬ IsMax j) where
  /-- The literal inclusion of the cell occurrence in the larger attaching batch. -/
  index : (A j hj).ι ↪ (B j hj).ι
  /-- The selected larger occurrence keeps the original generating arrow. -/
  label (i : (A j hj).ι) : (A j hj).π i = (B j hj).π (index i)
  /-- The characteristic map commutes with the successor-stage comparison. -/
  cell (i : (A j hj).ι) : (A j hj).cell i ≫ (δ).app (Order.succ j) =
    eqToHom (congrArg (fun z : d.I.toSet => z.1.right) (label i)) ≫ (B j hj).cell (index i)

/-- Select at a genuine stage, with an empty family when an old maximum becomes nonmaximal. -/
def prefixStageSelection (j : WithTop O) (hj : ¬ IsMax j) :
    ChosenPrefixStageSelection d hCell c s t hst k KS KL suffixS suffixL tailS tailL
      emptySource emptyTarget hSource hTarget j hj := by
  classical
  refine (@WithTop.recTopCoe O
    (fun j => ∀ hj : ¬ IsMax j,
      ChosenPrefixStageSelection d hCell c s t hst k KS KL suffixS suffixL tailS tailL
        emptySource emptyTarget hSource hTarget j hj)
    (fun h => (h isMax_top).elim) (fun old _ => ?_) j) hj
  if hmax : IsMax old then
    have empty := reindexedPrefix_oldMax_empty d KS smallRaw suffixS tailS
      emptySource emptyTarget hSource hTarget old hmax
    exact ⟨⟨fun i => (empty.false i).elim, fun {i} _ _ => (empty.false i).elim⟩,
      fun i => (empty.false i).elim, fun i => (empty.false i).elim⟩
  else
    exact ⟨idx old hmax, labels old hmax,
      reindexedPrefix_cell_old d hCell c s t hst k KS KL suffixS suffixL tailS tailL
        emptySource emptyTarget hSource hTarget old hmax⟩

local notation "selectAt" => prefixStageSelection d hCell c s t hst k KS KL
  suffixS suffixL tailS tailL emptySource emptyTarget hSource hTarget

/-- The actual smaller named prefix, on the completed order, is a subcomplex of the larger. -/
def selectedPrefix : CellularSubcomplex L where
  endpoint := _
  hom := _
  inclusion := incl
  complex := S
  comparison := δ
  comparison_bot := prefixInclusion_bottom d hCell c s t hst k KS KL suffixS suffixL tailS tailL
    emptySource emptyTarget hSource hTarget
  comparison_endpoint := prefixInclusion_endpoint d hCell c s t hst k KS KL
    suffixS suffixL tailS tailL emptySource emptyTarget hSource hTarget
  cellIndex j hj := (selectAt j hj).index
  label_eq j hj := (selectAt j hj).label
  cell_eq j hj := (selectAt j hj).cell

/-- At a genuine old attachment the selection uses the exact original dependent embedding. -/
theorem selectedPrefix_index_old (j : O) (hj : ¬ IsMax j) :
    (selectedPrefix d hCell c s t hst k KS KL suffixS suffixL tailS tailL
      emptySource emptyTarget hSource hTarget).cellIndex (j : WithTop O) (old_notMax j) =
      idx j hj := by
  change (selectAt (j : WithTop O) (old_notMax j)).index = idx j hj
  dsimp only [prefixStageSelection, WithTop.recTopCoe]
  rw [dite_eq_right hj]

end HomotopicalAlgebra.CellularNestedPrependedPrefixDiagrams
