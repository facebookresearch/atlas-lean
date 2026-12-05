/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.CellularOriginalClosedPrefixDiagram

open CategoryTheory Limits HomotopicalAlgebra
open CategoryTheory.SmallObject CellularNormalization OriginalFrontPrependCellular
open CellularOriginalPrependedCutoffCells CellularOriginalClosedPrefixDiagram

universe w v u

noncomputable section
set_option autoImplicit false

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

local notation "G" => prefixDiagram K d raw suffix tail emptySource emptyTarget hSource hTarget
local notation "α" =>
  eqToHom (prefixDiagram_eq K d raw suffix tail emptySource emptyTarget hSource hTarget)
local notation "χ" => CellularOriginalPrependedClosedPrefix.chart d K raw suffix tail
  emptySource emptyTarget hSource hTarget

omit [OrderBot J] [SuccOrder J] [WellFoundedLT J] in
public theorem original_closed_order_added_top :
    ((closedOrder (L := L) K).symm (⊤ : WithTop L)).1 = rawCutoff (L := L) K :=
  closedOrder_symm_val K (⊤ : WithTop L)

example (i j : L) (p : i ⟶ j) :
    (G).map (WithTop.coe_mono.functor.map p) ≫ (α).app (j : WithTop L) =
      (α).app (i : WithTop L) ≫ raw.F.map p := by
  let completed := rawComplete d.I raw emptySource emptyTarget hSource hTarget
  have nat := (α).naturality (WithTop.coe_mono.functor.map p)
  have rawMap : completed.F.map (WithTop.coe_mono.functor.map p) = raw.F.map p :=
    TransfiniteCompositionOfShape.OriginalWithTop.diagram_oldMap (Cocone.mk Y raw.incl) p
  exact nat.trans (congrArg (fun m => (α).app (i : WithTop L) ≫ m) rawMap)

example (i : L) :
    (G).map (homOfLE (le_top : (i : WithTop L) ≤ ⊤)) ≫ (χ).hom =
      (α).app (i : WithTop L) ≫ raw.incl.app i :=
  prefixDiagram_leg K d raw suffix tail emptySource emptyTarget hSource hTarget (i : WithTop L)

example : (α).app (⊤ : WithTop L) = (χ).hom :=
  prefixDiagram_top_chart K d raw suffix tail emptySource emptyTarget hSource hTarget
