/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.RelativeCellComplex.OriginalRelativeCellReindexing

/-!
# The original occurrences of a reindexed relative cell complex

Changing the order by an isomorphism keeps the whole dependent cell index,
its generator and its map to the unchanged endpoint.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits
open OriginalSuccessorReindexing (targetCast)

namespace HomotopicalAlgebra.RelativeCellComplex.OriginalOrderReindexing

universe u v w w' t ν

variable {C : Type u} [Category.{v} C]
  {J : Type w} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
  {K : Type w'} [LinearOrder K] [OrderBot K] [SuccOrder K] [WellFoundedLT K]
  {I : Type t} {A B : I → C} {g : ∀ i, A i ⟶ B i}
  {X Y : C} {f : X ⟶ Y} (r : RelativeCellComplex.{ν} (fun _ : K => g) f)
  (E : J ≃o K)

private theorem cells_eq {L : Type w'} [LinearOrder L] [OrderBot L] [SuccOrder L]
    [WellFoundedLT L] (c : RelativeCellComplex.{ν} (fun _ : L => g) f)
    (a b : c.Cells) (step : a.j = b.j) (index : HEq a.k b.k) : a = b := by
  cases a with
  | mk j hj i =>
    cases b with
    | mk j' hj' i' =>
      change j = j' at step
      subst j'
      have same : i = i' := eq_of_heq index
      subst i'
      rfl

/-- An occurrence remembers the transported stage and the literal original attaching index. -/
def toOriginalCell (a : (reindex r E).Cells) : r.Cells :=
  ⟨E a.j, notMax E a.j a.hj, a.k⟩

/-- Cast the whole dependent attaching index along an equality of its stages. -/
theorem reindexCellIndexType {i j : K} (h : i = j) (hi : ¬ IsMax i) (hj : ¬ IsMax j) :
    (r.attachCells i hi).ι = (r.attachCells j hj).ι := by
  cases h
  rfl

/-- The inverse returns to the original index of the very same chosen batch. -/
def fromOriginalCell (a : r.Cells) : (reindex r E).Cells :=
  let j := E.symm a.j
  let hj := notMax E.symm a.j a.hj
  ⟨j, hj, cast (reindexCellIndexType r (E.apply_symm_apply a.j)
    (notMax E j hj) a.hj).symm a.k⟩

/-- Replacing the stage order does not identify different attached occurrences. -/
theorem toOriginalCell_injective : Function.Injective (toOriginalCell r E) := by
  intro a b h
  have hj : a.j = b.j := E.injective (congrArg Cells.j h)
  have index_heq (a b : r.Cells) (h : a = b) : HEq a.k b.k := by
    subst b
    rfl
  exact cells_eq (reindex r E) a b hj (index_heq _ _ h)

/-- Decoding the inverse returns the literal original cell, not its label class. -/
theorem toOriginalCell_fromOriginalCell (a : r.Cells) :
    toOriginalCell r E (fromOriginalCell r E a) = a := by
  have hj := E.apply_symm_apply a.j
  have hk : HEq (toOriginalCell r E (fromOriginalCell r E a)).k a.k := cast_heq _ _
  exact cells_eq r _ _ hj hk

/-- A bijection of occurrences induced by the same order isomorphism. -/
def occurrenceEquiv : (reindex r E).Cells ≃ r.Cells where
  toFun := toOriginalCell r E
  invFun := fromOriginalCell r E
  left_inv a := toOriginalCell_injective r E
    (toOriginalCell_fromOriginalCell r E (toOriginalCell r E a))
  right_inv := toOriginalCell_fromOriginalCell r E

/-- The occurrence comparison retains the literal generator in the fixed family. -/
theorem occurrence_label (a : (reindex r E).Cells) : (occurrenceEquiv r E a).i = a.i := rfl

/-- The characteristic map followed by the reindexed endpoint leg is the original map. -/
theorem occurrence_endpoint (a : (reindex r E).Cells) :
    a.ι = (occurrenceEquiv r E a).ι := by
  let atStage := r.attachCells (E a.j) (notMax E a.j a.hj)
  let move := r.F.map (targetCast E a.j)
  let finish := r.incl.app (E (Order.succ a.j))
  have leg : move ≫ finish = r.incl.app (Order.succ (E a.j)) := by
    have natural := r.incl.naturality (targetCast E a.j)
    change move ≫ finish = r.incl.app (Order.succ (E a.j)) ≫ 𝟙 _ at natural
    exact natural.trans (Category.comp_id _)
  change ((reindex r E).attachCells a.j a.hj).cell a.k ≫ finish =
    atStage.cell a.k ≫ r.incl.app (Order.succ (E a.j))
  have read := characteristic r E a.j a.hj a.k
  exact (congrArg (fun m => m ≫ finish) read).trans
    ((Category.assoc _ _ _).trans (congrArg (fun m => atStage.cell a.k ≫ m) leg))

end HomotopicalAlgebra.RelativeCellComplex.OriginalOrderReindexing
