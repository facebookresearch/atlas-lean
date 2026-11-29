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

/-- **Well-sorted intermediate-code tree.** Relative to the Boolean operator classification
`returnsValue`, `WellSorted returnsValue t value` holds when the root of `t` has classification
`value` and every operand subtree is itself well sorted with classification `true`. Thus an
expression has only expression operands, and a statement may occur only at the root. Nullary
operators have no operand constraints. -/
inductive WellSorted {L : Language} (returnsValue : ∀ {n}, L.Functions n → Bool) :
    L.Term Empty → Bool → Prop
  /-- **Well-sorted operator application.** The result sort is the operator's classification;
  every operand must be a well-sorted expression. -/
  | func {n : Nat} (op : L.Functions n) {args : Fin n → L.Term Empty}
      (children : ∀ i, WellSorted (@returnsValue) (args i) true) :
      WellSorted (@returnsValue) (.func op args) (returnsValue op)

/-- **Instruction-selection tile.** A tile over the ranked operators of `L` has a root operator
`op` of arity `arity` with one pattern per operand. Variables of type `Unit` in those patterns
are holes; the root itself is not a hole. The tile has a natural-number priority and cost.
Its instruction template takes the optional result temporary, `none` for a statement root,
followed by the ordered list of hole temporaries. Temporaries are lists of natural numbers. -/
inductive Tile (L : Language) (Instr : Type*) where
  /-- **Rooted instruction template.** Form a tile from a root operator, its ordered operand
  patterns, priority, cost, and a template for the resulting instruction sequence. -/
  | mk {arity : Nat} (op : L.Functions arity) (operands : Fin arity → L.Term Unit)
      (priority cost : Nat) (emit : Option (List Nat) → List (List Nat) → List Instr)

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

/-- **Semantic validity of a tile.** Relative to a pure expression evaluator `eval`, a statement
state transformer `effect`, and a target instruction step `step`, consider every well-sorted tree
matched by the tile and every starting address, source state `s`, and temporary store. Assume
that the temporary at each hole address `addr ++ [i]` holds the value of that hole's tree at `s`.
Execute the instantiated template left to right using `List.foldl step`, with the optional
result address `some addr` for an expression or `none` for a statement. For an expression the
final source state must still be `s` and the destination must hold `eval tree s`. For a
statement the final source state must be `effect tree s`; no result is required. In both cases
all temporaries outside the tiling's address prefix must be preserved. These conditions do not
restrict the tile's priority or cost. The semantics are total functions, with control effects
represented by changes to the source state if needed.

Source: Andrew C. Myers, *Instruction Selection*, Cornell University CS 4120 (2022),
“Tiles as translations”. -/
inductive Tile.Valid {L : Language} {Instr State Value : Type*}
    (returnsValue : ∀ {n}, L.Functions n → Bool)
    (eval : L.Term Empty → State → Value) (effect : L.Term Empty → State → State)
    (step : State × (List Nat → Value) → Instr → State × (List Nat → Value)) :
    Tile L Instr → Prop
  /-- **Certify a template.** Prove the value or effect and the temporary frame condition after
  executing the template at every well-sorted match with the hole temporaries initialized. -/
  | intro {n : Nat} {op : L.Functions n} {operands : Fin n → L.Term Unit} {priority cost : Nat}
      {emit : Option (List Nat) → List (List Nat) → List Instr}
      (correct : ∀ {tree holes}, Matches L (.func op operands) tree holes →
        WellSorted returnsValue tree (returnsValue op) →
        ∀ (addr : List Nat) (s : State) (reg : List Nat → Value),
        (∀ i : Fin holes.length, reg (addr ++ [i.val]) = eval (holes.get i) s) →
        let result := if returnsValue op then some addr else none
        let targets := List.ofFn fun i : Fin holes.length ↦ addr ++ [i.val]
        let out := (emit result targets).foldl step (s, reg)
        (if returnsValue op then out.1 = s ∧ out.2 addr = eval tree s else out.1 = effect tree s) ∧
          ∀ t, ¬ addr <+: t → out.2 t = reg t) :
      Tile.Valid returnsValue eval effect step (.mk op operands priority cost emit)

end Cslib.InstructionSelection
