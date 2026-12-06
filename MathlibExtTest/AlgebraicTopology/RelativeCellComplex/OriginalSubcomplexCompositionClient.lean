/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.RelativeCellComplex.OriginalSubcomplexComposition

/-! # Tests for successive selections of original relative cells -/

public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

namespace HomotopicalAlgebra.CellularSubcomplex

universe u v w

variable {C : Type u} [Category.{v} C] {P : MorphismProperty C}
  {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {X Y : C} {f : X ⟶ Y}
  {c : RelativeCellComplex.{w} (fun _ : O => P.homFamily) f}
  (outer : CellularSubcomplex c) (inner : CellularSubcomplex outer.complex)

local notation "combined" => composeSelection outer inner

example : (combined).complex = inner.complex := rfl
example : (combined).inclusion = inner.inclusion ≫ outer.inclusion := rfl

example (stage : O) :
    inner.complex.incl.app stage ≫ (inner.inclusion ≫ outer.inclusion) =
      (inner.comparison.app stage ≫ outer.comparison.app stage) ≫ c.incl.app stage :=
  (combined).comparison_endpoint stage

example : inner.complex.isoBot.inv ≫
    (inner.comparison.app ⊥ ≫ outer.comparison.app ⊥) = c.isoBot.inv :=
  (combined).comparison_bot

/-- Two independently specified batch indices determine the actual selected occurrence. -/
theorem selected_cell_of_two_indices {stage : O} (notMax : ¬ IsMax stage)
    (i : (inner.complex.attachCells stage notMax).ι)
    (j : (outer.complex.attachCells stage notMax).ι)
    (k : (c.attachCells stage notMax).ι)
    (first : inner.cellIndex stage notMax i = j) (second : outer.cellIndex stage notMax j = k) :
    (combined).originalCell ⟨stage, notMax, i⟩ = ⟨stage, notMax, k⟩ := by
  have index : outer.cellIndex stage notMax (inner.cellIndex stage notMax i) = k :=
    (congrArg (outer.cellIndex stage notMax) first).trans second
  let cell : inner.complex.Cells := ⟨stage, notMax, i⟩
  have named := congrArg (fun idx => (⟨stage, notMax, idx⟩ : c.Cells)) index
  exact (composeSelection_originalCell outer inner cell).trans named

example (a : inner.complex.Cells) :
    a.ι ≫ (inner.inclusion ≫ outer.inclusion) =
      eqToHom (congrArg (fun generator : P.toSet => generator.1.right)
        ((inner.originalCell_label a).trans (outer.originalCell_label (inner.originalCell a)))) ≫
        (outer.originalCell (inner.originalCell a)).ι :=
  (combined).originalCell_inclusion a

example (a b : inner.complex.Cells) (_ : a.i = b.i) (different : a.j ≠ b.j) :
    (combined).originalCell a ≠ (combined).originalCell b := by
  intro same
  exact different (congrArg (fun cell => cell.j) same)

example : (combined).support = outer.originalCell '' inner.support :=
  composeSelection_support outer inner

end HomotopicalAlgebra.CellularSubcomplex
