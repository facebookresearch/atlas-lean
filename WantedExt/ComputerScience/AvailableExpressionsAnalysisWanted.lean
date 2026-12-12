/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.FixedPoints

/-!
# Available expressions analysis

Expressions use the scalar expression grammar of *Static Program Analysis*: variables,
constants, and binary operators. Control-flow paths include both endpoints and may repeat nodes.
All syntactic paths are considered, so infeasible paths can make the analysis conservative.
-/

@[expose] public section

namespace Cslib.StaticAnalysis.AvailableExpressions

/-- Scalar expressions over arbitrary alphabets of variables, constants and operators: a variable, a
constant, or a binary operator applied to two expressions. -/
inductive Expr (V C O : Type*) where
  | var : V → Expr V C O
  | const : C → Expr V C O
  | op : O → Expr V C O → Expr V C O → Expr V C O

/-- Nontrivial subexpressions, including an operator expression itself. -/
def Expr.exps {V C O : Type*} : Expr V C O → List (Expr V C O)
  | .var _ | .const _ => []
  | .op o a b => .op o a b :: (a.exps ++ b.exps)

/-- The variables occurring in an expression. -/
def Expr.vars {V C O : Type*} : Expr V C O → Set V
  | .var x => {x}
  | .const _ => ∅
  | .op _ a b => a.vars ∪ b.vars

/-- Statements distinguished by the available-expressions constraints: an assignment of an
expression to a variable, a branch condition, an output statement, or `skip`, which computes no
expression. -/
inductive Stmt (V C O : Type*) where
  | assign : V → Expr V C O → Stmt V C O
  | branch : Expr V C O → Stmt V C O
  | output : Expr V C O → Stmt V C O
  | skip : Stmt V C O

/-- Nontrivial expressions computed by a statement. -/
def Stmt.exps {V C O : Type*} : Stmt V C O → List (Expr V C O)
  | .assign _ e | .branch e | .output e => e.exps
  | .skip => []

/-- Variables assigned by a statement; the other statements do not assign variables. -/
def Stmt.writes {V C O : Type*} : Stmt V C O → Set V
  | .assign x _ => {x}
  | .branch _ | .output _ | .skip => ∅

/-- A program graph on a finite set of nodes: each node has a statement and a finite set of
predecessors, and the entry node has no predecessors and the statement `skip`, so it computes
nothing. -/
structure Program (ι V C O : Type*) [Fintype ι] where
  entry : ι
  pred : ι → Finset ι
  stmt : ι → Stmt V C O
  entry_pred : pred entry = ∅
  entry_stmt : stmt entry = .skip

/-- The finite universe of nontrivial expressions occurring in the program. -/
noncomputable def Program.exps {ι V C O : Type*} [Fintype ι]
    (P : Program ι V C O) : Finset (Expr V C O) := by
  classical
  exact Finset.univ.biUnion fun v => (P.stmt v).exps.toFinset

/-- An expression belonging to the finite program universe. -/
abbrev Program.Exp {ι V C O : Type*} [Fintype ι] (P : Program ι V C O) :=
  ↥P.exps

/-- Analysis values are expression sets ordered by reverse inclusion. -/
abbrev Program.Value {ι V C O : Type*} [Fintype ι] (P : Program ι V C O) :=
  (Set P.Exp)ᵒᵈ

/-- `exps(E)` as a set of program expressions. -/
def Program.subexps {ι V C O : Type*} [Fintype ι] (P : Program ι V C O)
    (E : Expr V C O) : Set P.Exp := {e | e.val ∈ E.exps}

/-- Expressions containing a specified variable. -/
def Program.containing {ι V C O : Type*} [Fintype ι] (P : Program ι V C O)
    (X : V) : Set P.Exp := {e | X ∈ e.val.vars}

/-- Predecessor output sets are intersected, including the empty intersection. -/
def Program.join {ι V C O : Type*} [Fintype ι] (P : Program ι V C O)
    (a : ι → P.Value) (v : ι) : Set P.Exp :=
  {e | ∀ w ∈ P.pred v, e ∈ OrderDual.ofDual (a w)}

/-- The transfer function of a node `v`, applied to a set `s` of program expressions: the empty set
at the entry; for an assignment `X = E`, the union of `s` and the nontrivial subexpressions of `E`,
without the expressions containing `X`; for a branch condition or output statement `E`, the union of
`s` and the nontrivial subexpressions of `E`; and `s` itself for `skip`. -/
noncomputable def Program.transfer {ι V C O : Type*} [Fintype ι]
    (P : Program ι V C O) (v : ι) (s : Set P.Exp) : Set P.Exp := by
  classical
  exact if v = P.entry then ∅ else
    match P.stmt v with
    | .assign X E => (s ∪ P.subexps E) \ P.containing X
    | .branch E | .output E => s ∪ P.subexps E
    | .skip => s

/-- The combined right-hand sides of the dataflow equations: given a value at every node, the value
at node `v` is the transfer function of `v` applied to the intersection of the values at the
predecessors of `v`, the whole universe of program expressions when `v` has none. -/
noncomputable def Program.constraints {ι V C O : Type*} [Fintype ι]
    (P : Program ι V C O) (a : ι → P.Value) : ι → P.Value :=
  fun v => P.transfer v (P.join a v)

/-- The expressions a node generates: none at the entry; for an assignment `X = E`, the nontrivial
subexpressions of `E` that do not contain `X`; for a branch condition or output statement `E`, the
nontrivial subexpressions of `E`; none for `skip`. -/
noncomputable def Program.gen {ι V C O : Type*} [Fintype ι]
    (P : Program ι V C O) (v : ι) : Set P.Exp := by
  classical
  exact if v = P.entry then ∅ else
    match P.stmt v with
    | .assign X E => P.subexps E \ P.containing X
    | .branch E | .output E => P.subexps E
    | .skip => ∅

/-- The expressions a node kills: every program expression at the entry, so that the entry's value
is empty; for an assignment to `X`, the expressions containing `X`; none for any other statement. -/
noncomputable def Program.kill {ι V C O : Type*} [Fintype ι]
    (P : Program ι V C O) (v : ι) : Set P.Exp := by
  classical
  exact if v = P.entry then Set.univ else
    match P.stmt v with
    | .assign X _ => P.containing X
    | .branch _ | .output _ | .skip => ∅

/-- The analysis value before a node: the empty set at the entry, and at every other node the
intersection of the values at its predecessors, the whole universe of program expressions when it
has none. -/
noncomputable def Program.before {ι V C O : Type*} [Fintype ι]
    (P : Program ι V C O) (a : ι → P.Value) (v : ι) : Set P.Exp := by
  classical
  exact if v = P.entry then ∅ else P.join a v

/-- A finite path from entry to a node, with edges directed from predecessor to successor. -/
def Program.Path {ι V C O : Type*} [Fintype ι] (P : Program ι V C O)
    (v : ι) (p : List ι) : Prop :=
  p.head? = some P.entry ∧ p.getLast? = some v ∧
    p.IsChain (fun w u => w ∈ P.pred u)

/-- A computation on the path with no subsequent write to any expression variable.
The computing statement is included in the write check because assignment follows RHS evaluation. -/
def Program.AvailableOn {ι V C O : Type*} [Fintype ι] (P : Program ι V C O)
    (p : List ι) (e : Expr V C O) : Prop :=
  ∃ pre n post, p = pre ++ n :: post ∧ e ∈ (P.stmt n).exps ∧
    ∀ w ∈ n :: post, ∀ X ∈ (P.stmt w).writes, X ∉ e.vars

/-- Expressions available after a node on every entry path. -/
def Program.availableAfter {ι V C O : Type*} [Fintype ι] (P : Program ι V C O)
    (v : ι) : Set P.Exp :=
  {e | ∀ p, P.Path v p → P.AvailableOn p e.val}

/-- Expressions available before a node on every entry path. -/
def Program.availableBefore {ι V C O : Type*} [Fintype ι] (P : Program ι V C O)
    (v : ι) : Set P.Exp :=
  {e | ∀ p, P.Path v p → P.AvailableOn p.dropLast e.val}

/-- **Available expressions analysis.** For a finite program graph, the powerset of its finite
nontrivial expression universe has reverse-inclusion order, bottom the whole universe, and top
the empty set. Intersect predecessor output sets and apply the entry, assignment, branch,
output, or other-statement constraint. These right-hand sides are monotone and have a least
solution in reverse inclusion, equivalently the largest family satisfying the constraints.
The solution is a forward must analysis: every reported expression has been computed and its
variables have not subsequently been assigned on every entry path. Before a nonentry node the
analysis reports the predecessor intersection; before entry it reports nothing, although entry's
empty predecessor intersection is the whole universe. Transfers have gen/kill form, with an
assignment generating only RHS subexpressions that do not contain its destination variable.

Source: A. Møller and M. I. Schwartzbach, *Static Program Analysis*, October 15, 2026,
Sections 2 (scalar syntax), 5.5 and 5.8, https://cs.au.dk/~amoeller/spa/.
See also A. C. Myers, *Redundancy elimination*, CS 4120, 2022,
https://courses.cs.cornell.edu/courses/cs4120/2022sp/notes/cse/index.html.
Finiteness is that of the source's program graph and occurring expressions, not of the
variable, constant, or operator alphabets. -/
theorem_wanted availableExpressionsAnalysis {ι V C O : Type*} [Fintype ι]
    (P : Program ι V C O) :
    (∀ s t : P.Value, s ≤ t ↔ OrderDual.ofDual t ⊆ OrderDual.ofDual s) ∧
    OrderDual.ofDual (⊥ : P.Value) = Set.univ ∧ OrderDual.ofDual (⊤ : P.Value) = ∅ ∧
    ∃ F : (ι → P.Value) →o (ι → P.Value),
      (∀ a, F a = P.constraints a) ∧
      (∀ a v, P.join a v = ⋂ w ∈ P.pred v, OrderDual.ofDual (a w)) ∧
      (∀ a, P.join a P.entry = Set.univ) ∧
      (∀ v s, P.transfer v s = P.gen v ∪ (s \ P.kill v)) ∧
      (∀ v X E, v ≠ P.entry → P.stmt v = .assign X E →
        P.gen v = P.subexps E \ P.containing X ∧ P.kill v = P.containing X) ∧
      ∃ a : ι → P.Value,
        IsLeast (Function.fixedPoints F) a ∧
        (∀ b, P.constraints b = b → ∀ v, OrderDual.ofDual (b v) ⊆ OrderDual.ofDual (a v)) ∧
        OrderDual.ofDual (a P.entry) = ∅ ∧
        (∀ v X E, v ≠ P.entry → P.stmt v = .assign X E →
          OrderDual.ofDual (a v) = (P.join a v ∪ P.subexps E) \ P.containing X) ∧
        (∀ v E, v ≠ P.entry → (P.stmt v = .branch E ∨ P.stmt v = .output E) →
          OrderDual.ofDual (a v) = P.join a v ∪ P.subexps E) ∧
        (∀ v, v ≠ P.entry → P.stmt v = .skip → OrderDual.ofDual (a v) = P.join a v) ∧
        (∀ v, OrderDual.ofDual (a v) ⊆ P.availableAfter v) ∧
        P.before a P.entry = ∅ ∧
        (∀ v, v ≠ P.entry → P.before a v = P.join a v) ∧
        (∀ v, P.before a v ⊆ P.availableBefore v)

end Cslib.StaticAnalysis.AvailableExpressions

end
