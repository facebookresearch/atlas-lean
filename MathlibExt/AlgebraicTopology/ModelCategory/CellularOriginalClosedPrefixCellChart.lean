/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.CellularOriginalClosedPrefixSuccessorChart
public import MathlibExt.AlgebraicTopology.ModelCategory.OriginalAttachmentCellEqualityReadback

/-!
# Characteristic maps of the actual closed prefix

The attachment is chosen in the flattened history, at the actual vertex
of the named closed prefix. Its characteristic map, after the original
successor-target chart, is the cell of the completed raw history at the
same decoded index. No map to the final endpoint is cancelled.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits
open CategoryTheory.SmallObject CellularNormalization OriginalFrontPrependCellular
open TransfiniteCompositionOfShape.FrontPrepend (append append_first)
open OriginalSuccessorReindexing (targetCast)

namespace HomotopicalAlgebra.CellularOriginalClosedPrefixAttachments

open CellularOriginalPrependedCutoffCells (O R history rawComplete rawCutoff innerHistory)
open CellularOriginalClosedPrefixDiagram (closedOrder prefixDiagram_eq)
open EffectiveCellularSubcomplexExtension (prefixNotMax prefixStepIso prefixSuccessorEq)

universe u v w t ν

section CastHistory

variable {C : Type u} [Category.{v} C] {I : Type t} {A B : I → C}
  (g : ∀ i, A i ⟶ B i)
  {V : Type w} [LinearOrder V] [OrderBot V] [SuccOrder V] [WellFoundedLT V]
  {P Q : C} {f f' : P ⟶ Q}

private theorem castHistory_cellHEq (h : f = f')
    (c : RelativeCellComplex.{ν} (fun _ : V => g) f) (j : V) (hj : ¬ IsMax j) :
    HEq (fun i => ((castHistory g h c).attachCells j hj).cell i)
      (fun i => (c.attachCells j hj).cell i) := by
  cases h
  rfl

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

local instance (j : WithBot J) : LinearOrder (O (L := L) K j) :=
  (shape (R (L := L)) K j).linearOrder
local instance (j : WithBot J) : OrderBot (O (L := L) K j) :=
  (shape (R (L := L)) K j).orderBot
local instance (j : WithBot J) : SuccOrder (O (L := L) K j) :=
  (shape (R (L := L)) K j).succOrder
local instance (j : WithBot J) : WellFoundedLT (O (L := L) K j) :=
  (shape (R (L := L)) K j).wellFounded
local instance : SuccOrder (Index (O (L := L) K)) := flatSuccOrder
local instance : WellFoundedLT (Index (O (L := L) K)) := lexWellFounded
local instance : OrderTop (O (L := L) K (⊥ : WithBot J)) :=
  inferInstanceAs (OrderTop (WithTop L))

local notation "Pfx" => closedPrefix d K raw suffix tail emptySource emptyTarget hSource hTarget
local notation "D" => rawComplete d.I raw emptySource emptyTarget hSource hTarget
local notation "N" => history d.I K raw suffix tail emptySource emptyTarget hSource hTarget
local notation "cut" => rawCutoff (L := L) K
local notation "E" => OrderIso.symm (closedOrder (L := L) K)
local notation "hDiag" => prefixDiagram_eq K d raw suffix tail
  emptySource emptyTarget hSource hTarget
local notation "qStep" => prefixSuccessorStepIso d K raw suffix tail
  emptySource emptyTarget hSource hTarget

variable (j : WithTop L) (hj : ¬ IsMax j)

local notation "Patt" => prefixAttachment d K raw suffix tail
  emptySource emptyTarget hSource hTarget j hj
local notation "Datt" => RelativeCellComplex.attachCells D j hj
local notation "hCofans" => prefixAttachment_sameCofans d K raw suffix tail
  emptySource emptyTarget hSource hTarget j hj

/-- The original prefix and completed characteristic families differ only by equality transports. -/
theorem prefixAttachment_cellHEq : HEq (fun i => (Patt).cell i) (fun i => (Datt).cell i) := by
  let stage := (E) j
  let hStage := prefixStage_notMax K j hj
  let hFlat := prefixNotMax stage hStage
  let outer := append suffix f
  let H := innerHistory d.I K raw suffix tail emptySource emptyTarget hSource hTarget
  let G := fun _ : WithBot J => d.I.homFamily
  let rawStep := (N).attachCells stage.1 hFlat
  let iso := prefixStepIso d N cut stage hStage
  let endCast := (prefixSuccessorEq stage hStage).symm
  have stepRight : iso.hom.right = eqToHom (congrArg (N).F.obj endCast) :=
    eqToHom_map (N).F endCast
  have hp : HEq (fun i => (Patt).cell i) (fun i => rawStep.cell i) :=
    SameCofans.cellHEq_ofArrowIso rawStep iso _ stepRight
  let innerStep := (H ⊥).attachCells j hj
  let innerIso := innerStepArrowIso G outer H (⊥ : WithBot J) j hj
  let middle := CellularNormalization.innerAttachment G outer H (⊥ : WithBot J) j hj
  have hf : rawStep = middle :=
    CellTrace.normalizedAttachment_inner G outer H emptySource emptyTarget hSource hTarget
      (⊥ : WithBot J) j hFlat hj
  have hm : HEq (fun i => rawStep.cell i) (fun i => middle.cell i) := hf.symm ▸ HEq.rfl
  let diagram' := diagram outer.F (innerPresentations G outer H)
  let edge := flat_succ_inner (K := O (L := L) K) (⊥ : WithBot J) j hj
  let p := congrArg Arrow.mk (diagram_inner_map outer.F (innerPresentations G outer H)
    (⊥ : WithBot J) (Order.le_succ j)).symm
  have castRight : (eqToHom p).right = 𝟙 _ :=
    (Arrow.eqToHom_right p).trans (eqToHom_refl _ _)
  have hiRight : innerIso.hom.right = eqToHom (congrArg diagram'.obj edge.symm) := by
    change (eqToHom p).right ≫ diagram'.map (eqToHom edge.symm) = _
    exact (congrArg (fun m => m ≫ diagram'.map (eqToHom edge.symm)) castRight).trans
      ((Category.id_comp _).trans (eqToHom_map diagram' edge.symm))
  have hi : HEq (fun i => middle.cell i) (fun i => innerStep.cell i) :=
    SameCofans.cellHEq_ofArrowIso innerStep innerIso _ hiRight
  have hc : HEq (fun i => innerStep.cell i) (fun i => (Datt).cell i) :=
    castHistory_cellHEq d.I.homFamily (append_first suffix f).symm
      (retarget d.I.homFamily (R (L := L)) D suffix.isoBot.symm) j hj
  exact hp.trans (hm.trans (hi.trans hc))

/-- The actual prefix successor chart reads back every cell at its decoded completed index. -/
theorem prefixAttachment_cellReadback : (hCofans).CellReadback (((qStep) j).hom.right) := by
  let chart := (qStep) j
  let p := congrArg (Pfx).F.obj ((E).map_succ j).symm
  let q := Functor.congr_obj hDiag (Order.succ j)
  have hChart : chart.hom.right = eqToHom (p.trans q) := by
    change (Pfx).F.map (targetCast E j) ≫ (eqToHom hDiag).app (Order.succ j) = _
    exact (congrArg₂ (· ≫ ·) (eqToHom_map (Pfx).F _) (eqToHom_app hDiag _)).trans
      (eqToHom_trans _ _)
  exact SameCofans.cellReadback_of_heq hCofans chart.hom.right _ hChart
    (prefixAttachment_cellHEq d K raw suffix tail emptySource emptyTarget hSource hTarget j hj)

end HomotopicalAlgebra.CellularOriginalClosedPrefixAttachments
