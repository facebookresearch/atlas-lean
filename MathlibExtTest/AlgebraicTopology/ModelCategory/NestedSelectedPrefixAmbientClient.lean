/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.CellularNestedPrependedSelectedAmbientOccurrences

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

local instance clientSelectedOccLinearS (j : WithBot JS) :
    LinearOrder (CellularOriginalPrependedCutoffCells.O (L := O) KS j) :=
  (shape (CellularOriginalPrependedCutoffCells.R (L := O)) KS j).linearOrder
local instance clientSelectedOccBotS (j : WithBot JS) :
    OrderBot (CellularOriginalPrependedCutoffCells.O (L := O) KS j) :=
  (shape (CellularOriginalPrependedCutoffCells.R (L := O)) KS j).orderBot
local instance clientSelectedOccSuccS (j : WithBot JS) :
    SuccOrder (CellularOriginalPrependedCutoffCells.O (L := O) KS j) :=
  (shape (CellularOriginalPrependedCutoffCells.R (L := O)) KS j).succOrder
local instance clientSelectedOccWfS (j : WithBot JS) :
    WellFoundedLT (CellularOriginalPrependedCutoffCells.O (L := O) KS j) :=
  (shape (CellularOriginalPrependedCutoffCells.R (L := O)) KS j).wellFounded
local instance clientSelectedOccFlatSuccS :
    SuccOrder (Index (CellularOriginalPrependedCutoffCells.O (L := O) KS)) := flatSuccOrder
local instance clientSelectedOccFlatWfS :
    WellFoundedLT (Index (CellularOriginalPrependedCutoffCells.O (L := O) KS)) := lexWellFounded


local instance clientSelectedOccLinearL (j : WithBot JL) :
    LinearOrder (CellularOriginalPrependedCutoffCells.O (L := O) KL j) :=
  (shape (CellularOriginalPrependedCutoffCells.R (L := O)) KL j).linearOrder
local instance clientSelectedOccBotL (j : WithBot JL) :
    OrderBot (CellularOriginalPrependedCutoffCells.O (L := O) KL j) :=
  (shape (CellularOriginalPrependedCutoffCells.R (L := O)) KL j).orderBot
local instance clientSelectedOccSuccL (j : WithBot JL) :
    SuccOrder (CellularOriginalPrependedCutoffCells.O (L := O) KL j) :=
  (shape (CellularOriginalPrependedCutoffCells.R (L := O)) KL j).succOrder
local instance clientSelectedOccWfL (j : WithBot JL) :
    WellFoundedLT (CellularOriginalPrependedCutoffCells.O (L := O) KL j) :=
  (shape (CellularOriginalPrependedCutoffCells.R (L := O)) KL j).wellFounded
local instance clientSelectedOccFlatSuccL :
    SuccOrder (Index (CellularOriginalPrependedCutoffCells.O (L := O) KL)) := flatSuccOrder
local instance clientSelectedOccFlatWfL :
    WellFoundedLT (Index (CellularOriginalPrependedCutoffCells.O (L := O) KL)) := lexWellFounded

open CellularOriginalClosedPrefixAttachments (reindexedPrefix reindexedPrefixAmbientEquiv
  reindexedPrefixAmbient_endpoint reindexedPrefix_oldMax_empty)
open CellularNestedPrependedPrefixCofanMaps (prefixIndex)
open TransfiniteCompositionOfShape.OriginalWithTop (old_notMax)

local notation "S" => reindexedPrefix d KS smallRaw suffixS tailS
  emptySource emptyTarget hSource hTarget
local notation "T" => selectedPrefix d hCell c s t hst k KS KL suffixS suffixL tailS tailL
  emptySource emptyTarget hSource hTarget
local notation "readS" => reindexedPrefixAmbientEquiv d KS smallRaw suffixS tailS
  emptySource emptyTarget hSource hTarget
local notation "readL" => reindexedPrefixAmbientEquiv d KL largeRaw suffixL tailL
  emptySource emptyTarget hSource hTarget
local notation "NS" => history d.I KS smallRaw suffixS tailS
  emptySource emptyTarget hSource hTarget
local notation "NL" => history d.I KL largeRaw suffixL tailL
  emptySource emptyTarget hSource hTarget
local notation "cutS" => rawCutoff (L := O) KS
local notation "cutL" => rawCutoff (L := O) KL
local notation "embed" => selectedAmbientEmbedding d hCell c s t hst k KS KL
  suffixS suffixL tailS tailL emptySource emptyTarget hSource hTarget
local notation "idx" => prefixIndex d hCell c s t hst k KS KL suffixS suffixL tailS tailL
  emptySource emptyTarget hSource hTarget
local notation "sameLabel" => selectedAmbient_label d hCell c s t hst k KS KL
  suffixS suffixL tailS tailL emptySource emptyTarget hSource hTarget

-- The same selected occurrence reaches both original endpoints through their own cutoff legs.
example (x : (S).Cells) :
    x.ι ≫ (NS).incl.app cutS = ((readS) x).1.ι ∧
      x.ι ≫ (T).inclusion ≫ (NL).incl.app cutL =
        eqToHom (congrArg (fun z : d.I.toSet => z.1.right) (sameLabel x)) ≫
          ((readL) ((T).originalCell x)).1.ι := by
  exact ⟨reindexedPrefixAmbient_endpoint d KS smallRaw suffixS tailS
    emptySource emptyTarget hSource hTarget x,
    selectedAmbient_endpoint d hCell c s t hst k KS KL suffixS suffixL tailS tailL
      emptySource emptyTarget hSource hTarget x⟩

-- The larger occurrence lies at the original first-block position of the old stage.
example (x : (S).Cells) : ((embed) ((readS) x)).1.j = vertex (⊥ : WithBot JL) x.j := by
  rw [selectedAmbientEmbedding_occurrence]
  rfl

-- The dependent occurrence index is the original selection on the old batch.
example (j : O) (hj : ¬ IsMax j) (i : ((S).attachCells (j : WithTop O) (old_notMax j)).ι) :
    HEq ((embed) ((readS) ⟨j, old_notMax j, i⟩)).1.k (idx j hj i) := by
  rw [selectedAmbientEmbedding_occurrence]
  change HEq ((T).cellIndex (j : WithTop O) (old_notMax j) i) (idx j hj i)
  rw [selectedPrefix_index_old d hCell c s t hst k KS KL suffixS suffixL tailS tailL
    emptySource emptyTarget hSource hTarget j hj]
  rfl

/-- On an old stage, `originalCell` reads the recorded dependent attachment index. -/
public theorem original_selected_prefix_cell_index
    (j : O) (hj : ¬ IsMax j) (i : ((S).attachCells (j : WithTop O) (old_notMax j)).ι) :
    HEq ((T).originalCell ⟨j, old_notMax j, i⟩).k (idx j hj i) := by
  change HEq ((T).cellIndex (j : WithTop O) (old_notMax j) i) (idx j hj i)
  rw [selectedPrefix_index_old d hCell c s t hst k KS KL suffixS suffixL tailS tailL
    emptySource emptyTarget hSource hTarget j hj]
  rfl

-- No occurrence originates at the empty old-maximum batch.
example (j : O) (hmax : IsMax j) :
    IsEmpty (((T).complex.attachCells (j : WithTop O) (old_notMax j)).ι) :=
  reindexedPrefix_oldMax_empty d KS smallRaw suffixS tailS
    emptySource emptyTarget hSource hTarget j hmax

end HomotopicalAlgebra.CellularNestedPrependedPrefixDiagrams
