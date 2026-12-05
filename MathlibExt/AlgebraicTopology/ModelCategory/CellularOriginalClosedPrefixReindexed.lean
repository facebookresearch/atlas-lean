/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.CellularOriginalClosedPrefixSuccessorChart
public import MathlibExt.AlgebraicTopology.RelativeCellComplex.OriginalRelativeCellReindexing

/-!
# The named closed relative history on the original completed order

The relative history retains the actual closed-prefix endpoint and root.
Only its order is changed. The chosen bottom and endpoint legs agree with
the original completed diagram through its existing charts.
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

section CastHistory

variable {C : Type u} [Category.{v} C] {I : Type t} {A B : I → C}
  (g : ∀ i, A i ⟶ B i)
  {V : Type w} [LinearOrder V] [OrderBot V] [SuccOrder V] [WellFoundedLT V]
  {P Q : C} {f f' : P ⟶ Q}

private theorem castHistory_diagram (h : f = f')
    (c : RelativeCellComplex.{ν} (fun _ : V => g) f) : (castHistory g h c).F = c.F := by
  cases h
  rfl

private theorem castHistory_bottom (h : f = f')
    (c : RelativeCellComplex.{ν} (fun _ : V => g) f) :
    (castHistory g h c).isoBot.inv ≫ (eqToHom (castHistory_diagram g h c)).app ⊥ =
      c.isoBot.inv := by
  cases h
  exact Category.comp_id _

end CastHistory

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

local instance reindexedLinearOrder (j : WithBot J) : LinearOrder (O (L := L) K j) :=
  (shape (R (L := L)) K j).linearOrder
local instance reindexedOrderBot (j : WithBot J) : OrderBot (O (L := L) K j) :=
  (shape (R (L := L)) K j).orderBot
local instance reindexedSuccOrder (j : WithBot J) : SuccOrder (O (L := L) K j) :=
  (shape (R (L := L)) K j).succOrder
local instance reindexedWellFounded (j : WithBot J) : WellFoundedLT (O (L := L) K j) :=
  (shape (R (L := L)) K j).wellFounded
local instance reindexedFlatSuccOrder : SuccOrder (Index (O (L := L) K)) := flatSuccOrder
local instance reindexedFlatWellFounded : WellFoundedLT (Index (O (L := L) K)) := lexWellFounded
local instance reindexedOrderTop : OrderTop (O (L := L) K (⊥ : WithBot J)) :=
  inferInstanceAs (OrderTop (WithTop L))

local notation "Pfx" => closedPrefix d K raw suffix tail emptySource emptyTarget hSource hTarget
local notation "D" => rawComplete d.I raw emptySource emptyTarget hSource hTarget
local notation "E" => OrderIso.symm (closedOrder (L := L) K)
local notation "hDiag" => prefixDiagram_eq K d raw suffix tail
  emptySource emptyTarget hSource hTarget

/-- The actual named closed relative cell complex reindexed to the completed raw order. -/
abbrev reindexedPrefix := reindex Pfx E

local notation "S" => reindexedPrefix d K raw suffix tail emptySource emptyTarget hSource hTarget

/-- The actual reindexing retains the chosen prefix diagram. -/
theorem reindexedPrefix_diagram : (S).F =
    prefixDiagram K d raw suffix tail emptySource emptyTarget hSource hTarget := rfl

/-- The original endpoint chart compares every actual reindexed cocone leg. -/
theorem reindexedPrefix_endpoint (j : WithTop L) :
    (S).incl.app j ≫ (chart d K raw suffix tail emptySource emptyTarget hSource hTarget).hom =
      (eqToHom hDiag).app j ≫ (D).incl.app j :=
  prefixDiagram_leg K d raw suffix tail emptySource emptyTarget hSource hTarget j

/-- The original root chart compares the two actual bottom maps. -/
theorem reindexedPrefix_bottom :
    (S).isoBot.inv ≫ (eqToHom hDiag).app ⊥ = (D).isoBot.inv := by
  let block := first d.I.homFamily (R (L := L)) K D suffix
  let retargeted := retarget d.I.homFamily (R (L := L)) D suffix.isoBot.symm
  let arrowEq := (append_first suffix f).symm
  let castDiagram := castHistory_diagram d.I.homFamily arrowEq retargeted
  have bottomMap : (Pfx).F.map (eqToHom (E).map_bot.symm) = 𝟙 ((Pfx).F.obj ⊥) := by
    have h : (E).map_bot.symm = (rfl : (⊥ : Set.Iic (rawCutoff (L := L) K)) = ⊥) :=
      Subsingleton.elim _ _
    exact (congrArg (fun p => (Pfx).F.map (eqToHom p)) h).trans ((Pfx).F.map_id _)
  have prefixBottom : (Pfx).isoBot.inv = block.isoBot.inv := Category.id_comp _
  have bottom : (S).isoBot.inv = block.isoBot.inv :=
    (bottomLeg Pfx E).trans
      ((congrArg (fun m => (Pfx).isoBot.inv ≫ m) bottomMap).trans
        ((Category.comp_id _).trans prefixBottom))
  have chartBottom : (eqToHom hDiag).app (⊥ : WithTop L) = (eqToHom castDiagram).app ⊥ :=
    (eqToHom_app _ _).trans (eqToHom_app castDiagram _).symm
  exact (congrArg₂ (· ≫ ·) bottom chartBottom).trans
    ((castHistory_bottom d.I.homFamily arrowEq retargeted).trans (Category.id_comp _))

end HomotopicalAlgebra.CellularOriginalClosedPrefixAttachments
