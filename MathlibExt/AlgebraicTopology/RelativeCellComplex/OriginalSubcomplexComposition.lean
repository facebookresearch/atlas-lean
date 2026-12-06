/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.RelativeCellComplex.OriginalSubcomplexMaps

/-!
# Composition of selected relative cell complexes

On the unchanged order, one selection inside another gives a selection of
original occurrences. Both comparisons compose, with the same root,
endpoint legs and successive transports of each generating label.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits MorphismProperty

namespace HomotopicalAlgebra.CellularSubcomplex

universe u v w

variable {C : Type u} [Category.{v} C] {P : MorphismProperty C}
  {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {X Y : C} {f : X ⟶ Y}
  {c : RelativeCellComplex.{w} (fun _ : O => P.homFamily) f}
  (outer : CellularSubcomplex c) (inner : CellularSubcomplex outer.complex)

private theorem rightCast_comp {a b d : P.toSet} (h : a = b) (k : b = d) :
    eqToHom (congrArg (fun p : P.toSet => p.1.right) h) ≫
      eqToHom (congrArg (fun p : P.toSet => p.1.right) k) =
        eqToHom (congrArg (fun p : P.toSet => p.1.right) (h.trans k)) := by
  cases h
  cases k
  simp

/-- Selecting cells twice retains the original smaller history and composes its inclusion. -/
def composeSelection : CellularSubcomplex c where
  endpoint := inner.endpoint
  hom := inner.hom
  inclusion := inner.inclusion ≫ outer.inclusion
  complex := inner.complex
  comparison := inner.comparison ≫ outer.comparison
  comparison_bot := by
    change inner.complex.isoBot.inv ≫ (inner.comparison.app ⊥ ≫ outer.comparison.app ⊥) = _
    rw [← Category.assoc, inner.comparison_bot, outer.comparison_bot]
  comparison_endpoint j := by
    change inner.complex.incl.app j ≫ (inner.inclusion ≫ outer.inclusion) =
      (inner.comparison.app j ≫ outer.comparison.app j) ≫ c.incl.app j
    rw [← Category.assoc, inner.comparison_endpoint, Category.assoc,
      outer.comparison_endpoint, Category.assoc]
  cellIndex j hj := (inner.cellIndex j hj).trans (outer.cellIndex j hj)
  label_eq j hj i := (inner.label_eq j hj i).trans (outer.label_eq j hj (inner.cellIndex j hj i))
  cell_eq j hj i := by
    let middle := inner.cellIndex j hj i
    let atStage := c.attachCells j hj
    let finish := atStage.cell (outer.cellIndex j hj middle)
    have h := inner.label_eq j hj i
    have k := outer.label_eq j hj middle
    change (inner.complex.attachCells j hj).cell i ≫
      (inner.comparison.app (Order.succ j) ≫ outer.comparison.app (Order.succ j)) =
      eqToHom (congrArg (fun p : P.toSet => p.1.right) (h.trans k)) ≫ finish
    rw [← Category.assoc, inner.cell_eq, Category.assoc, outer.cell_eq, ← Category.assoc]
    exact congrArg (fun m => m ≫ finish) (rightCast_comp h k)

/-- The original stage and the entire dependent attaching index compose. -/
theorem composeSelection_originalCell (a : inner.complex.Cells) :
    (composeSelection outer inner).originalCell a = outer.originalCell (inner.originalCell a) :=
  rfl

/-- The occurrence embedding for the composite is the composite of the actual embeddings. -/
theorem composeSelection_cellEmbedding :
    (composeSelection outer inner).cellEmbedding =
      inner.cellEmbedding.trans outer.cellEmbedding := by
  ext a
  rfl

/-- The support is the image of the inner support under the actual outer occurrence map. -/
theorem composeSelection_support :
    (composeSelection outer inner).support = outer.originalCell '' inner.support := by
  ext a
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨inner.originalCell b, ⟨b, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
    exact ⟨b, rfl⟩

end HomotopicalAlgebra.CellularSubcomplex
