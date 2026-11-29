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

Use the function symbols of a `FirstOrder.Language` as the ranked operators of
closed intermediate-code trees. A schematic pattern uses a predicate on the
operators at each covered node, so, for example, a single node can accept all
literal operators of arity zero. The template receives the matched tree and
can use its concrete literals, labels, or other operator data.

## References

* Andrew C. Myers, *Instruction Selection*, Cornell University CS 4120 lecture
  notes (2022), “Mapping instructions to tiles”, “Tiles as translations”, and
  “Tiling branches”, <https://courses.cs.cornell.edu/courses/cs4120/2022sp/notes/tiles/index.html>.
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

/-- **Schematic tree pattern.** A pattern over `L` is a hole, or an operator node of fixed arity
with a predicate on the operators of that arity and one ordered pattern per operand. Each hole
occurrence is separate, even if two occurrences match equal subtrees. -/
inductive Pattern (L : Language) where
  /-- **Pattern hole.** One occurrence accepting any closed subtree. -/
  | hole
  /-- **Operator pattern.** The root must satisfy `accepts`, with subpatterns indexed in operand
  order. -/
  | func {n : Nat} (accepts : L.Functions n → Prop) (args : Fin n → Pattern L)

/-- **Schematic instruction-selection tile.** A tile carries a rooted operator pattern (its
root is not a hole) and a natural-number priority. Its natural-number cost may depend on
which closed tree matches the pattern. Its instruction template receives that matched tree,
the optional result temporary (`none` for a statement), and the ordered list of hole
addresses. Addresses are lists of natural numbers. -/
structure Tile (L : Language) (Instr : Type*) where
  /-- **Root arity.** The number of operands of the root operator. -/
  arity : Nat
  /-- **Accepted root operators.** The predicate on symbols of arity `arity`. -/
  accepts : L.Functions arity → Prop
  /-- **Operand patterns.** One subpattern for each operand in order. -/
  operands : Fin arity → Pattern L
  /-- **Tile priority.** A larger number wins the greedy comparison. -/
  priority : Nat
  /-- **Instance cost.** The natural-number contribution of the tile at a matched tree. -/
  cost : L.Term Empty → Nat
  /-- **Instruction template.** Instantiate with the matched tree, optional result temporary
  and ordered hole addresses. -/
  emit : L.Term Empty → Option (List Nat) → List (List Nat) → List Instr

variable {L : Language} {Instr : Type*}

/-- **Rooted pattern of a tile.** Assemble the root predicate and ordered operand patterns
into one operator pattern. -/
def Tile.pattern (tile : Tile L Instr) : Pattern L := .func tile.accepts tile.operands

/-- **Pattern matching with ordered holes.** `Matches p tree holes` holds when each covered
operator of the closed tree has the arity of the corresponding pattern node and satisfies
its predicate. `holes` lists the subtrees at hole occurrences from left to right. A hole
contributes its subtree once; an operator concatenates its operands' contributions in
increasing operand index. A pattern with no holes contributes the empty list. -/
inductive Matches : Pattern L → L.Term Empty → List (L.Term Empty) → Prop
  /-- **Hole match.** A single hole matches any closed term and yields that term alone. -/
  | hole (tree : L.Term Empty) : Matches .hole tree [tree]
  /-- **Schematic operator match.** Check the root predicate at the same arity and concatenate
  the operand matches' hole lists in order. -/
  | func {n : Nat} {accepts : L.Functions n → Prop} {op : L.Functions n} (accepted : accepts op)
      {ps : Fin n → Pattern L} {ts : Fin n → L.Term Empty} (holes : Fin n → List (L.Term Empty))
      (children : ∀ i, Matches (ps i) (ts i) (holes i)) :
      Matches (.func accepts ps) (.func op ts) (List.ofFn holes).flatten

/-- **Pattern of a constructed tile.** Its pattern has the supplied root predicate and operand
patterns. -/
@[simp] theorem Tile.pattern_mk {n : Nat} (accepts : L.Functions n → Prop)
    (ps : Fin n → Pattern L) (p : Nat) (c : L.Term Empty → Nat)
    (e : L.Term Empty → Option (List Nat) → List (List Nat) → List Instr) :
    (Tile.mk n accepts ps p c e).pattern = .func accepts ps := by
  simp only [Tile.pattern]

/-- **Priority of a constructed tile.** The priority equals the supplied priority. -/
@[simp] theorem Tile.priority_mk {n : Nat} (accepts : L.Functions n → Prop)
    (ps : Fin n → Pattern L) (p : Nat) (c : L.Term Empty → Nat)
    (e : L.Term Empty → Option (List Nat) → List (List Nat) → List Instr) :
    (Tile.mk n accepts ps p c e).priority = p := rfl

/-- **Cost of a constructed tile.** Its cost function is the supplied instance cost. -/
@[simp] theorem Tile.cost_mk {n : Nat} (accepts : L.Functions n → Prop)
    (ps : Fin n → Pattern L) (p : Nat) (c : L.Term Empty → Nat)
    (e : L.Term Empty → Option (List Nat) → List (List Nat) → List Instr) :
    (Tile.mk n accepts ps p c e).cost = c := rfl

/-- **Emission from a constructed tile.** Its emitter is the supplied instruction template. -/
@[simp] theorem Tile.emit_mk {n : Nat} (accepts : L.Functions n → Prop)
    (ps : Fin n → Pattern L) (p : Nat) (c : L.Term Empty → Nat)
    (e : L.Term Empty → Option (List Nat) → List (List Nat) → List Instr) :
    (Tile.mk n accepts ps p c e).emit = e := rfl

/-- **Semantic validity of a tile.** Relative to a pure expression evaluator `eval`, a statement
state transformer `effect`, and a target instruction step `step`, consider every well-sorted tree
matched by the tile and every starting address, source state `s`, and temporary store. Assume
that each hole address `addr ++ [i]` holds the value of that hole's tree at `s`. Instantiate the
template with the matched tree, the result address (`some addr` for an expression and `none`
for a statement), and the ordered hole addresses. Execute its code left to right using
`List.foldl step`. For an expression the final source state must still be `s` and the destination
must hold `eval tree s`. For a statement the final source state must be `effect tree s`. Both
cases preserve all temporaries outside the address prefix. The semantics are total functions;
control effects can be represented by changes to the source state.

Source: Andrew C. Myers, *Instruction Selection*, Cornell University CS 4120 (2022),
“Tiles as translations” and “Tiling branches”. -/
inductive Tile.Valid {State Value : Type*}
    (returnsValue : ∀ {n}, L.Functions n → Bool)
    (eval : L.Term Empty → State → Value) (effect : L.Term Empty → State → State)
    (step : State × (List Nat → Value) → Instr → State × (List Nat → Value))
    (tile : Tile L Instr) : Prop
  /-- **Certify a template.** Prove the value or effect and the temporary frame condition after
  executing the template at every well-sorted match with the hole temporaries initialized. -/
  | intro (correct : ∀ {n} {op : L.Functions n} {args : Fin n → L.Term Empty} {holes},
        Matches tile.pattern (.func op args) holes →
        WellSorted returnsValue (.func op args) (returnsValue op) →
        ∀ (addr : List Nat) (s : State) (reg : List Nat → Value),
        (∀ i : Fin holes.length, reg (addr ++ [i.val]) = eval (holes.get i) s) →
        let result := if returnsValue op then some addr else none
        let targets := List.ofFn fun i : Fin holes.length ↦ addr ++ [i.val]
        let tree : L.Term Empty := .func op args
        let out := (tile.emit tree result targets).foldl step (s, reg)
        (if returnsValue op then out.1 = s ∧ out.2 addr = eval tree s else out.1 = effect tree s) ∧
          ∀ t, ¬ addr <+: t → out.2 t = reg t) :
      Tile.Valid returnsValue eval effect step tile

end Cslib.InstructionSelection
