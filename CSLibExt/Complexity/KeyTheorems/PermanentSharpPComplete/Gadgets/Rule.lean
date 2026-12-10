/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod

/-!
# The grid rule of Valiant's reduction

The zero-one matrix of the reduction from a dense CNF formula as a grid rule (see
`MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid`). Each cell holds nine fixed
vertices and four ladders. Offset kinds: `0` the clause vertex `ρ` (the clause head in column
`0`, the variable hub in row `0`), `1` and `2` the true and false path vertices of a variable,
`3, …, 6` the exclusive-or gadget, `7, 8` an all-ones two-vertex block, and `9 + 2 e`, `10 + 2 e`
the two ladders realising the edge of weight `-1` number `e` of the gadget.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets

open Grid Cslib.Complexity.DenseSAT

/-- Vertices of kind `κ` in a cell with slot `sl`, in row `0` when `r0` and in column `0` when
`s0`, that take part in a gadget (the others are isolated with a self-loop). -/
def activeKind (sl : Option Bool) (r0 s0 : Bool) (κ : Fin 14) : Prop :=
  (κ = 0 ∧ ¬ (r0 = true ∧ s0 = true)) ∨ ((κ = 1 ∨ κ = 2) ∧ r0 = false ∧ s0 = false) ∨
    (3 ≤ κ ∧ κ ≤ 12 ∧ sl.isSome)

instance (sl : Option Bool) (r0 s0 : Bool) (κ : Fin 14) : Decidable (activeKind sl r0 s0 κ) := by
  unfold activeKind; infer_instance

/-- The vertex of kind `κ` carries a self-loop. -/
def selfLoop (sl : Option Bool) (r0 s0 sLast : Bool) (κ : Fin 14) : Prop :=
  ¬ activeKind sl r0 s0 κ ∨ (κ = 0 ∧ r0 = false ∧ s0 = true ∧ sLast = false) ∨
    (κ = 0 ∧ r0 = false ∧ s0 = false ∧ sl.isSome) ∨
    ((κ = 1 ∨ κ = 2) ∧ r0 = false ∧ s0 = false) ∨
    ((κ = 4 ∨ κ = 5 ∨ (7 ≤ κ ∧ κ ≤ 12)) ∧ sl.isSome)

instance (sl : Option Bool) (r0 s0 sLast : Bool) (κ : Fin 14) :
    Decidable (selfLoop sl r0 s0 sLast κ) := by
  unfold selfLoop; infer_instance

/-- **The edges out of a vertex of kind `κ`** (other than self-loops), as a function of
`κ`. -/
def edgeRule (sl sl' : Option Bool) (fr fs : Feat) (κ' : Fin 14) (fj : Feat) : ℕ → Bool
  -- clause vertex, clause head or variable hub
  | 0 =>
    -- clause ring edge into an empty slot, clause back edges, port into the gadget
    decide (fr.first = false ∧ fr.eq = true ∧
      ((κ' = 0 ∧ fs.succ = true ∧ sl' = none) ∨
        (κ' = 0 ∧ fs.lt = true ∧ ((fs.first' = true ∧ fs.last = false) ∨ sl'.isSome)) ∨
        (κ' = 3 ∧ fs.succ = true ∧ sl'.isSome))) ||
    -- variable hub: first edges of the two paths, port into the gadget
    decide (fr.first = true ∧ fs.first = false ∧ fr.succ = true ∧ fs.eq = true ∧
      ((κ' = 1 ∧ sl' ≠ some true) ∨ (κ' = 2 ∧ sl' ≠ some false) ∨ (κ' = 6 ∧ sl'.isSome)))
  -- true path
  | 1 => decide (fr.first = false ∧ fs.first = false ∧ fs.eq = true ∧
      ((fr.succ = true ∧ κ' = 1 ∧ sl' ≠ some true) ∨
        (fr.last = true ∧ fr.first' = true ∧ κ' = 0) ∨
        (fr.succ = true ∧ κ' = 6 ∧ sl' = some true)))
  -- false path
  | 2 => decide (fr.first = false ∧ fs.first = false ∧ fs.eq = true ∧
      ((fr.succ = true ∧ κ' = 2 ∧ sl' ≠ some false) ∨
        (fr.last = true ∧ fr.first' = true ∧ κ' = 0) ∨
        (fr.succ = true ∧ κ' = 6 ∧ sl' = some false)))
  -- gadget vertex `0`: to gadget vertex `2` and to the path vertex of its literal
  | 3 => decide (fr.eq = true ∧ fs.eq = true ∧
      ((κ' = 5 ∧ sl.isSome) ∨ (κ' = 1 ∧ sl = some true) ∨ (κ' = 2 ∧ sl = some false)))
  -- gadget vertex `1`: to gadget vertices `0`, `2` and the first vertex of ladder `0`
  | 4 => decide (fr.eq = true ∧ fs.eq = true ∧ sl.isSome ∧
      (κ' = 3 ∨ κ' = 5 ∨ (κ' = 9 ∧ fj.first' = true)))
  -- gadget vertex `2`: to gadget vertices `0`, `3` and the first vertex of ladder `1`
  | 5 => decide (fr.eq = true ∧ fs.eq = true ∧ sl.isSome ∧
      (κ' = 3 ∨ κ' = 6 ∨ (κ' = 11 ∧ fj.first' = true)))
  -- gadget vertex `3`: to gadget vertex `1` and to the clause vertex
  | 6 => decide (fr.eq = true ∧ fs.eq = true ∧ sl.isSome ∧ (κ' = 4 ∨ κ' = 0))
  -- the all-ones two-vertex block
  | 7 => decide (fr.eq = true ∧ fs.eq = true ∧ sl.isSome ∧ κ' = 8)
  | 8 => decide (fr.eq = true ∧ fs.eq = true ∧ sl.isSome ∧ κ' = 7)
  -- ladder `0`, from gadget vertex `1` to gadget vertex `3`
  | 9 => decide (fr.eq = true ∧ fs.eq = true ∧ sl.isSome ∧
      (κ' = 6 ∨ (κ' = 9 ∧ fj.succ = true) ∨ (κ' = 10 ∧ fj.eq = true ∧ fj.last = false)))
  | 10 => decide (fr.eq = true ∧ fs.eq = true ∧ sl.isSome ∧ κ' = 9 ∧ fj.succ = true)
  -- ladder `1`, from gadget vertex `2` to gadget vertex `1`
  | 11 => decide (fr.eq = true ∧ fs.eq = true ∧ sl.isSome ∧
      (κ' = 4 ∨ (κ' = 11 ∧ fj.succ = true) ∨ (κ' = 12 ∧ fj.eq = true ∧ fj.last = false)))
  | 12 => decide (fr.eq = true ∧ fs.eq = true ∧ sl.isSome ∧ κ' = 11 ∧ fj.succ = true)
  | _ => false

/-- **The entry rule of the reduction:** a self-loop or an edge listed by `edgeRule`. -/
def valRule (sl sl' : Option Bool) (fr fs : Feat) (κ κ' : Fin 14) (fj : Feat) : Bool :=
  decide (fr.eq = true ∧ fs.eq = true ∧ κ = κ' ∧ fj.eq = true ∧
      selfLoop sl fr.first fs.first fs.last κ) ||
    edgeRule sl sl' fr fs κ' fj κ

/-- **The grid rule of the reduction:** nine fixed vertices and four ladders per cell. -/
def valiantRule : GridRule where
  B₀ := 9
  B₁ := 4
  rule := valRule

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets
