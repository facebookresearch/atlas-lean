/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.CellularOriginalPrependedCutoffCells

open CategoryTheory Limits HomotopicalAlgebra
open CategoryTheory.SmallObject CellularNormalization OriginalFrontPrependCellular
open CellularOriginalPrependedCutoffCells

universe w v u

noncomputable section
set_option autoImplicit false

variable {C : Type u} [Category.{v} C] (P : MorphismProperty C)
  {L J : Type w} [LinearOrder L] [OrderBot L] [SuccOrder L] [WellFoundedLT L]
  [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
  (K : J → OriginalInnerShape.{w})
  {X Y Z : C} {f : X ⟶ Y} {e : Y ⟶ Z}
  (raw : RelativeCellComplex.{w} (fun _ : L => P.homFamily) f)
  (suffix : TransfiniteCompositionOfShape J e)
  (tail : ∀ j : J, RelativeCellComplex.{w} (fun _ : (K j).carrier => P.homFamily)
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

local notation "H" => history P K raw suffix tail emptySource emptyTarget hSource hTarget
local notation "E" => cells P K raw suffix tail emptySource emptyTarget hSource hTarget

public theorem original_prepended_cutoff_range :
    let _ : SuccOrder (Index (O (L := L) K)) := flatSuccOrder
    let _ : WellFoundedLT (Index (O (L := L) K)) := lexWellFounded
    ∀ z : (H).Cells, z ∈ Set.range E ↔ z.j < rawCutoff (L := L) K :=
  mem_cells P K raw suffix tail emptySource emptyTarget hSource hTarget

example (a : raw.Cells) :
    (E a).j < rawCutoff (L := L) K ∧ (E a).i = a.i ∧
      (E a).ι = eqToHom (congrArg (fun i : P.toSet => i.1.right)
        (label P K raw suffix tail emptySource emptyTarget hSource hTarget a)) ≫ a.ι ≫ e :=
  ⟨(mem_cells P K raw suffix tail emptySource emptyTarget hSource hTarget (E a)).1 ⟨a, rfl⟩,
    label P K raw suffix tail emptySource emptyTarget hSource hTarget a,
    cell P K raw suffix tail emptySource emptyTarget hSource hTarget a⟩

example :
    cutoffMap P K raw suffix tail emptySource emptyTarget hSource hTarget ≫
      (H).incl.app (rawCutoff (L := L) K) = e :=
  cutoffMap_comp P K raw suffix tail emptySource emptyTarget hSource hTarget
