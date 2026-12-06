/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.CellularNestedPrependedSelectedPrefix
public import MathlibExt.AlgebraicTopology.ModelCategory.CellularOriginalClosedPrefixAmbientOccurrences

/-!
# Selected occurrences in the two original flattened histories

Both closed-prefix occurrence charts retain the chosen cellular subcomplex
embedding. The original cutoff maps read its selected characteristic map
in each flattened history without changing either suffix.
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

local instance selectedOccLinearS (j : WithBot JS) :
    LinearOrder (CellularOriginalPrependedCutoffCells.O (L := O) KS j) :=
  (shape (CellularOriginalPrependedCutoffCells.R (L := O)) KS j).linearOrder
local instance selectedOccBotS (j : WithBot JS) :
    OrderBot (CellularOriginalPrependedCutoffCells.O (L := O) KS j) :=
  (shape (CellularOriginalPrependedCutoffCells.R (L := O)) KS j).orderBot
local instance selectedOccSuccS (j : WithBot JS) :
    SuccOrder (CellularOriginalPrependedCutoffCells.O (L := O) KS j) :=
  (shape (CellularOriginalPrependedCutoffCells.R (L := O)) KS j).succOrder
local instance selectedOccWfS (j : WithBot JS) :
    WellFoundedLT (CellularOriginalPrependedCutoffCells.O (L := O) KS j) :=
  (shape (CellularOriginalPrependedCutoffCells.R (L := O)) KS j).wellFounded
local instance selectedOccFlatSuccS :
    SuccOrder (Index (CellularOriginalPrependedCutoffCells.O (L := O) KS)) := flatSuccOrder
local instance selectedOccFlatWfS :
    WellFoundedLT (Index (CellularOriginalPrependedCutoffCells.O (L := O) KS)) := lexWellFounded


local instance selectedOccLinearL (j : WithBot JL) :
    LinearOrder (CellularOriginalPrependedCutoffCells.O (L := O) KL j) :=
  (shape (CellularOriginalPrependedCutoffCells.R (L := O)) KL j).linearOrder
local instance selectedOccBotL (j : WithBot JL) :
    OrderBot (CellularOriginalPrependedCutoffCells.O (L := O) KL j) :=
  (shape (CellularOriginalPrependedCutoffCells.R (L := O)) KL j).orderBot
local instance selectedOccSuccL (j : WithBot JL) :
    SuccOrder (CellularOriginalPrependedCutoffCells.O (L := O) KL j) :=
  (shape (CellularOriginalPrependedCutoffCells.R (L := O)) KL j).succOrder
local instance selectedOccWfL (j : WithBot JL) :
    WellFoundedLT (CellularOriginalPrependedCutoffCells.O (L := O) KL j) :=
  (shape (CellularOriginalPrependedCutoffCells.R (L := O)) KL j).wellFounded
local instance selectedOccFlatSuccL :
    SuccOrder (Index (CellularOriginalPrependedCutoffCells.O (L := O) KL)) := flatSuccOrder
local instance selectedOccFlatWfL :
    WellFoundedLT (Index (CellularOriginalPrependedCutoffCells.O (L := O) KL)) := lexWellFounded

open CellularOriginalClosedPrefixAttachments (reindexedPrefix reindexedPrefixAmbientEquiv
  reindexedPrefixAmbient_label reindexedPrefixAmbient_endpoint)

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

/-- Transport the actual subcomplex embedding to the two original before-cutoff occurrence types. -/
def selectedAmbientEmbedding : {b : (NS).Cells // b.j < cutS} ↪ {b : (NL).Cells // b.j < cutL} :=
  (Equiv.symm readS).toEmbedding.trans ((T).cellEmbedding.trans (Equiv.toEmbedding readL))

local notation "embed" => selectedAmbientEmbedding d hCell c s t hst k KS KL
  suffixS suffixL tailS tailL emptySource emptyTarget hSource hTarget

/-- On the recorded small occurrence the transported embedding reads the same larger occurrence. -/
theorem selectedAmbientEmbedding_occurrence (x : (S).Cells) :
    (embed) ((readS) x) = (readL) ((T).originalCell x) := by
  change (readL) ((T).originalCell ((Equiv.symm readS) ((readS) x))) = _
  exact congrArg (fun y => (readL) ((T).originalCell y)) (Equiv.symm_apply_apply readS x)

/-- The recorded generator is unchanged when read in the larger flattened history. -/
theorem selectedAmbient_label (x : (S).Cells) :
    x.i = ((readL) ((T).originalCell x)).1.i :=
  ((T).originalCell_label x).trans
    (reindexedPrefixAmbient_label d KL largeRaw suffixL tailL emptySource emptyTarget
      hSource hTarget ((T).originalCell x)).symm

/-- The chosen prefix inclusion and the larger cutoff leg give the original larger cell map. -/
theorem selectedAmbient_endpoint (x : (S).Cells) :
    x.ι ≫ (T).inclusion ≫ (NL).incl.app cutL =
      eqToHom (congrArg (fun z : d.I.toSet => z.1.right)
        (selectedAmbient_label d hCell c s t hst k KS KL suffixS suffixL tailS tailL
          emptySource emptyTarget hSource hTarget x)) ≫ ((readL) ((T).originalCell x)).1.ι := by
  let y := (T).originalCell x
  let p := eqToHom (congrArg (fun z : d.I.toSet => z.1.right) ((T).originalCell_label x))
  let tip := (NL).incl.app cutL
  have endpoint : y.ι ≫ tip = ((readL) y).1.ι :=
    reindexedPrefixAmbient_endpoint d KL largeRaw suffixL tailL emptySource emptyTarget
      hSource hTarget y
  change x.ι ≫ (T).inclusion ≫ tip = p ≫ ((readL) y).1.ι
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun u => u ≫ tip) ((T).originalCell_inclusion x)).trans
      ((Category.assoc _ _ _).trans (congrArg (fun u => p ≫ u) endpoint)))

end HomotopicalAlgebra.CellularNestedPrependedPrefixDiagrams
