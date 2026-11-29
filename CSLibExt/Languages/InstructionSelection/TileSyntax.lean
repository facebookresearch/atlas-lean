/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.OfFn
public import Mathlib.ModelTheory.Syntax

/-!
# Instruction-selection tile syntax

Use the function symbols of a `FirstOrder.Language` as ranked intermediate-code
operators: a term over `Empty` is an operator tree, and a variable of type `Unit`
in a pattern marks one hole. Each occurrence is a separate hole, even when
several occurrences match equal subtrees.

## References

* Andrew C. Myers, *Instruction Selection*, Cornell University CS 4120 lecture
  notes (2022), “Mapping instructions to tiles” and “Tiles as translations”,
  <https://courses.cs.cornell.edu/courses/cs4120/2022sp/notes/tiles/index.html>.
-/

public section

namespace Cslib.InstructionSelection

open FirstOrder

/-- **Instruction-selection tile.** A tile over the ranked operators of `L` has a root operator
`op` of arity `arity` with one pattern per operand. Variables of type `Unit` in those patterns
are holes; the root itself is not a hole. The tile has a natural-number priority and cost.
Its instruction template takes the optional result temporary followed by the ordered list of
optional hole temporaries, where `none` denotes a statement with no value. Temporaries are
represented by lists of natural numbers. -/
inductive Tile (L : Language) (Instr : Type*) where
  /-- **Rooted instruction template.** Form a tile from a root operator, its ordered operand
  patterns, priority, cost, and a template for the resulting instruction sequence. -/
  | mk {arity : Nat} (op : L.Functions arity) (operands : Fin arity → L.Term Unit)
      (priority cost : Nat) (emit : Option (List Nat) → List (Option (List Nat)) → List Instr)

/-- **Pattern matching with ordered holes.** `Matches L p t holes` holds when the pattern `p`
agrees with the closed term `t` at each operator, including its arity, and `holes` is the list of
subtrees at the variable occurrences of `p`, in left-to-right order. A variable matches any closed
term and contributes that term once; an operator concatenates the contributions of its operands
in increasing operand index. A pattern with no holes contributes the empty list. -/
inductive Matches (L : Language) : L.Term Unit → L.Term Empty → List (L.Term Empty) → Prop
  /-- **Hole match.** A single hole matches any closed term and yields that term alone. -/
  | hole (tree : L.Term Empty) : Matches L (.var ()) tree [tree]
  /-- **Operator match.** Match the same root operator and concatenate the operand matches' lists
  in order. -/
  | func {n : Nat} (op : L.Functions n) {ps : Fin n → L.Term Unit}
      {ts : Fin n → L.Term Empty} (holes : Fin n → List (L.Term Empty))
      (children : ∀ i, Matches L (ps i) (ts i) (holes i)) :
      Matches L (.func op ps) (.func op ts) (List.ofFn holes).flatten

end Cslib.InstructionSelection
