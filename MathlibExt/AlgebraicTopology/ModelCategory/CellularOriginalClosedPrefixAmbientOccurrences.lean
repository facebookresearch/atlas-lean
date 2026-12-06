/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.CellularOriginalClosedPrefixReindexed
public import MathlibExt.AlgebraicTopology.ModelCategory.OriginalClosedPrefixOccurrences
public import MathlibExt.AlgebraicTopology.RelativeCellComplex.OriginalRelativeCellReindexingOccurrences

/-!
# The original ambient occurrences of a reindexed closed prefix

Reading a cell in the actual reindexed closed prefix is the original
first-block occurrence strictly before the cutoff. The original cutoff
leg sends its characteristic map to the literal ambient endpoint cell.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits
open CategoryTheory.SmallObject CellularNormalization OriginalFrontPrependCellular
open TransfiniteCompositionOfShape.FrontPrepend (append_first)

namespace HomotopicalAlgebra.CellularOriginalClosedPrefixAttachments

open CellularOriginalPrependedCutoffCells (O R history rawComplete rawCutoff)
open CellularOriginalClosedPrefixDiagram
  (closedOrder prefixDiagram prefixDiagram_eq prefixDiagram_leg)
open CellularOriginalPrependedClosedPrefix (chart)
open RelativeCellComplex.OriginalOrderReindexing (reindex bottomLeg)

universe u v w t ν


variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData C κ)
  {L J : Type w} [LinearOrder L] [OrderBot L] [SuccOrder L] [WellFoundedLT L]
  [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
  (K : J → OriginalInnerShape.{w})
  {X Y Z : C} {f : X ⟶ Y} {e : Y ⟶ Z}
  (raw : RelativeCellComplex.{w} (fun _ : L => d.I.homFamily) f)
  (suffix : TransfiniteCompositionOfShape J e)
  (tail : ∀ j : J, RelativeCellComplex.{w} (fun _ : (K j).carrier => d.I.homFamily)
    (suffix.F.map (homOfLE (Order.le_succ j))))
  (emptySource emptyTarget : Cofan (fun i : PEmpty.{w + 1} => (i.elim : C)))
  (hSource : IsColimit emptySource) (hTarget : IsColimit emptyTarget)

local instance occReindexLinearOrder (j : WithBot J) : LinearOrder (O (L := L) K j) :=
  (shape (R (L := L)) K j).linearOrder
local instance occReindexOrderBot (j : WithBot J) : OrderBot (O (L := L) K j) :=
  (shape (R (L := L)) K j).orderBot
local instance occReindexSuccOrder (j : WithBot J) : SuccOrder (O (L := L) K j) :=
  (shape (R (L := L)) K j).succOrder
local instance occReindexWellFounded (j : WithBot J) : WellFoundedLT (O (L := L) K j) :=
  (shape (R (L := L)) K j).wellFounded
local instance occReindexFlatSuccOrder : SuccOrder (Index (O (L := L) K)) := flatSuccOrder
local instance occReindexFlatWellFounded : WellFoundedLT (Index (O (L := L) K)) := lexWellFounded
local instance occReindexOrderTop : OrderTop (O (L := L) K (⊥ : WithBot J)) :=
  inferInstanceAs (OrderTop (WithTop L))

local notation "Pfx" => closedPrefix d K raw suffix tail emptySource emptyTarget hSource hTarget
local notation "D" => rawComplete d.I raw emptySource emptyTarget hSource hTarget
local notation "E" => OrderIso.symm (closedOrder (L := L) K)
local notation "hDiag" => prefixDiagram_eq K d raw suffix tail
  emptySource emptyTarget hSource hTarget

open RelativeCellComplex.OriginalOrderReindexing
open OriginalClosedPrefixOccurrences (cellAtEndpoint)

local notation "S" => reindexedPrefix d K raw suffix tail emptySource emptyTarget hSource hTarget
local notation "N" => history d.I K raw suffix tail emptySource emptyTarget hSource hTarget
local notation "cut" => rawCutoff (L := L) K

/-- The actual reindexed prefix occurrences are the original flattened occurrences before cutoff. -/
abbrev reindexedPrefixAmbientEquiv : (S).Cells ≃ {a : (N).Cells // a.j < cut} :=
  (RelativeCellComplex.OriginalOrderReindexing.occurrenceEquiv Pfx E).trans
    (OriginalClosedPrefixOccurrences.occurrenceEquiv d N cut)

local notation "decode" => reindexedPrefixAmbientEquiv d K raw suffix tail
  emptySource emptyTarget hSource hTarget

/-- Reading an occurrence uses the actual first-block position of its stage. -/
theorem reindexedPrefixAmbient_stage (a : (S).Cells) : (decode a).1.j = ((E) a.j).1 := rfl

/-- Reading an occurrence retains the selected generator, including its dependent index. -/
theorem reindexedPrefixAmbient_label (a : (S).Cells) : (decode a).1.i = a.i := rfl

/-- After the original cutoff leg, the reindexed cell is the literal flattened endpoint cell. -/
theorem reindexedPrefixAmbient_endpoint (a : (S).Cells) :
    a.ι ≫ (N).incl.app cut = (decode a).1.ι := by
  let b := RelativeCellComplex.OriginalOrderReindexing.occurrenceEquiv Pfx E a
  have h := RelativeCellComplex.OriginalOrderReindexing.occurrence_endpoint Pfx E a
  exact (congrArg (fun m => m ≫ (N).incl.app cut) h).trans (cellAtEndpoint d N cut b)

end HomotopicalAlgebra.CellularOriginalClosedPrefixAttachments
