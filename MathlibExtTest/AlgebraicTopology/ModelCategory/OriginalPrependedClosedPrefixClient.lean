/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.CellularOriginalPrependedClosedPrefix

open CategoryTheory Limits HomotopicalAlgebra
open CategoryTheory.SmallObject CellularNormalization OriginalFrontPrependCellular
open CellularOriginalPrependedCutoffCells CellularOriginalPrependedClosedPrefix
open EffectiveCellularSubcomplexExtension (prefixComplex)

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

local notation "H" => history d.I K raw suffix tail emptySource emptyTarget hSource hTarget
local notation "x" => rawCutoff (L := L) K
local notation "P" => prefixComplex d H x
local notation "E" => rawCellsEquiv d K raw suffix tail emptySource emptyTarget hSource hTarget
local notation "χ" => chart d K raw suffix tail emptySource emptyTarget hSource hTarget

public theorem original_prepended_closed_prefix_root :
    let _ : SuccOrder (Index (O (L := L) K)) := flatSuccOrder
    let _ : WellFoundedLT (Index (O (L := L) K)) := lexWellFounded
    ((P).isoBot.inv ≫ (P).incl.app ⊥) ≫ (χ).hom = f :=
  rootAtCut d K raw suffix tail emptySource emptyTarget hSource hTarget

example (a : raw.Cells) :
    (E).symm (E a) = a ∧
    ((OriginalClosedPrefixOccurrences.occurrenceEquiv d H x (E a)).1) =
      cells d.I K raw suffix tail emptySource emptyTarget hSource hTarget a :=
  ⟨(E).symm_apply_apply a,
    rawCellsEquiv_ambient d K raw suffix tail emptySource emptyTarget hSource hTarget a⟩

example (a : raw.Cells) :
    (E a).ι ≫ (χ).hom =
      eqToHom (congrArg (fun i : d.I.toSet => i.1.right)
        (rawCellsEquiv_label d K raw suffix tail emptySource emptyTarget hSource hTarget a)) ≫
        a.ι :=
  cellAtCut d K raw suffix tail emptySource emptyTarget hSource hTarget a
