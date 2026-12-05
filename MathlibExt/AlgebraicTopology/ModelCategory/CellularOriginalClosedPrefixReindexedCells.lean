/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.CellularOriginalClosedPrefixReindexed
public import MathlibExt.AlgebraicTopology.ModelCategory.CellularOriginalClosedPrefixAttachments

/-!
# Characteristic cells of the reindexed closed prefix

The recorded characteristic map compares through the original successor
chart without changing its index. At an old maximum the original completed
attachment is empty and stays empty after the change of order.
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

local instance cellReindexLinearOrder (j : WithBot J) : LinearOrder (O (L := L) K j) :=
  (shape (R (L := L)) K j).linearOrder
local instance cellReindexOrderBot (j : WithBot J) : OrderBot (O (L := L) K j) :=
  (shape (R (L := L)) K j).orderBot
local instance cellReindexSuccOrder (j : WithBot J) : SuccOrder (O (L := L) K j) :=
  (shape (R (L := L)) K j).succOrder
local instance cellReindexWellFounded (j : WithBot J) : WellFoundedLT (O (L := L) K j) :=
  (shape (R (L := L)) K j).wellFounded
local instance cellReindexFlatSuccOrder : SuccOrder (Index (O (L := L) K)) := flatSuccOrder
local instance cellReindexFlatWellFounded : WellFoundedLT (Index (O (L := L) K)) := lexWellFounded
local instance cellReindexOrderTop : OrderTop (O (L := L) K (⊥ : WithBot J)) :=
  inferInstanceAs (OrderTop (WithTop L))

local notation "Pfx" => closedPrefix d K raw suffix tail emptySource emptyTarget hSource hTarget
local notation "D" => rawComplete d.I raw emptySource emptyTarget hSource hTarget
local notation "E" => OrderIso.symm (closedOrder (L := L) K)
local notation "hDiag" => prefixDiagram_eq K d raw suffix tail
  emptySource emptyTarget hSource hTarget

open CellularOriginalClosedPrefixAttachments
  (prefixSuccessorStepIso prefixSuccessorStepIso_right prefixAttachment prefixAttachment_sameCofans)
open RelativeCellComplex.OriginalOrderReindexing (characteristic)

local notation "S" => reindexedPrefix d K raw suffix tail emptySource emptyTarget hSource hTarget
local notation "At" => prefixAttachment d K raw suffix tail emptySource emptyTarget hSource hTarget
local notation "stepIso" => prefixSuccessorStepIso d K raw suffix tail
  emptySource emptyTarget hSource hTarget

/-- On the new order the index still belongs to the literal chosen prefix attachment. -/
theorem reindexedPrefix_characteristic (j : WithTop L) (hj : ¬ IsMax j) (i : ((At) j hj).ι) :
    ((S).attachCells j hj).cell i ≫ (eqToHom hDiag).app (Order.succ j) =
      ((At) j hj).cell i ≫ ((stepIso) j).hom.right := by
  have read := characteristic Pfx E j hj i
  have chartRight := prefixSuccessorStepIso_right d K raw suffix tail
    emptySource emptyTarget hSource hTarget j
  let a := (At) j hj
  let move := (Pfx).F.map (CategoryTheory.OriginalSuccessorReindexing.targetCast E j)
  let α := (eqToHom hDiag).app (Order.succ j)
  change ((S).attachCells j hj).cell i ≫ α = a.cell i ≫ ((stepIso) j).hom.right
  have first : ((S).attachCells j hj).cell i ≫ α = (a.cell i ≫ move) ≫ α :=
    congrArg (fun m => m ≫ α) read
  exact first.trans ((Category.assoc _ _ _).trans
    (congrArg (fun m => a.cell i ≫ m) chartRight.symm))

/-- The reindexed attachment at an old maximum has no occurrence. -/
theorem reindexedPrefix_oldMax_empty (j : L) (hmax : IsMax j) :
    IsEmpty (((S).attachCells (j : WithTop L)
      (TransfiniteCompositionOfShape.OriginalWithTop.old_notMax j)).ι) := by
  let hj := TransfiniteCompositionOfShape.OriginalWithTop.old_notMax j
  let data := prefixAttachment_sameCofans d K raw suffix tail
    emptySource emptyTarget hSource hTarget (j : WithTop L) hj
  have h := TransfiniteCompositionOfShape.OriginalWithTop.attachment_max_index
    d.I.homFamily raw emptySource emptyTarget hSource hTarget j hmax
  exact ⟨fun i => (cast (data.1.trans h) i).elim⟩

end HomotopicalAlgebra.CellularOriginalClosedPrefixAttachments
