/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Logic.Function.Basic

/-!
# Syntax and semantics of the memory-safe language

Syntax, states, values and the denotational semantics of the block-structured,
manually managed, memory-safe imperative language of Azevedo de Amorim, Hriţcu
and Pierce. Block identifiers come from a countably infinite set `I`; values are
integers, booleans, the invalid pointer `nil` and pointers `(i, n)`; states pair
a local store with a heap, both finite partial maps; expression evaluation is
total; and each command denotes a partial map from states to outcomes (a state,
`error`, or nontermination).

The syntax and expression evaluation are defined directly. The command
denotation is the wanted data `memorySafeDenotation`, specified by
`CmdDenotation`: one equation per command, following the source figures. The
denotation is exposed on the finite-state subtype `FinState`, so every
successful outcome is a finite state by construction. The frame-notation
operations (`State.blocks`, `State.ids`, `State.vars`, `Cmd.vars`,
`State.union`, renaming by `Equiv.Perm I`) are defined directly; `#` on the page
is `Disjoint`.

Two appendix refinements are not part of this page. The allocation-set plumbing
(`⟦c⟧₊` and `finalids`) is proof machinery for the frame theorems; here
allocation existentially picks an identifier fresh for the whole state, which is
exactly what the page states. The paper leaves `vars(c)` informal; here it
collects the variables occurring in `c`.

## References

- A. Azevedo de Amorim, C. Hriţcu and B. C. Pierce, "The meaning of memory
  safety", Principles of Security and Trust (POST 2018), arXiv:1705.07354v3,
  `https://arxiv.org/abs/1705.07354v3`: Section 2, Figure 1 and the Appendix,
  Figures 5–6 (syntax, states and values, errors, fresh and initialized
  allocation, opaque identifiers), Section 3.1, Figure 2 (notation), and the
  Appendix, Figures 3–6 (expression evaluation and the denotational semantics of
  commands).
-/

@[expose] public section

universe u

namespace Cslib.MemorySafety

/-- **Variables.** Local variables of the memory-safe language, identified by name. -/
abbrev Var := String

/-- **Values.** A value is an integer, a boolean, the invalid pointer `nil`, or a
pointer `(i, n)` of a block identifier `i ∈ I` and an offset `n ∈ ℤ`. -/
inductive Value (I : Type u) where
  | int (n : ℤ)
  | bool (b : Bool)
  | nil
  | ptr (block : I) (offset : ℤ)

/-- **Binary operators.** Addition, subtraction, multiplication, equality,
less-than-or-equal, conjunction and disjunction. -/
inductive BinOp where
  | add
  | sub
  | mul
  | eq
  | le
  | and
  | or

/-- **Expressions.** Variables, boolean and integer constants, `nil`, binary
operator applications, negation and pointer-offset extraction. -/
inductive Expr where
  | var (x : Var)
  | bool (b : Bool)
  | int (n : ℤ)
  | nil
  | binop (op : BinOp) (left right : Expr)
  | not (e : Expr)
  | offset (e : Expr)

/-- **Commands.** Assignment, heap read and write, allocation and deallocation,
`skip`, conditionals, loops and sequencing. -/
inductive Cmd where
  | skip
  | seq (first second : Cmd)
  | ite (guard : Expr) (thenBranch elseBranch : Cmd)
  | while (guard : Expr) (body : Cmd)
  | assign (x : Var) (e : Expr)
  | read (x : Var) (e : Expr)
  | write (addr val : Expr)
  | alloc (x : Var) (e : Expr)
  | free (e : Expr)

/-- **States.** A state pairs a local store `l`, mapping variables to values,
with a heap `m`, mapping pointers to values. Both are partial maps, written as
option-valued functions; finiteness is the predicate `State.Finite`. The
language's states are the finite ones, packaged as `FinState`. -/
structure State (I : Type u) where
  /-- Local store: finite partial map from variables to values. -/
  l : Var → Option (Value I)
  /-- Heap: finite partial map from block-identifier/offset pairs to values. -/
  m : I × ℤ → Option (Value I)

/-- **Finite states.** Both the local store and the heap are defined on finite
sets, so a finite state is a pair of finite partial maps. -/
def State.Finite {I : Type u} (s : State I) : Prop :=
  { x | ∃ (v : Value I), s.l x = some v }.Finite ∧
    { p | ∃ (v : Value I), s.m p = some v }.Finite

/-- **States of the language.** The subtype of finite states: a local store and
a heap, both finite partial maps. The command denotation is exposed on this
subtype, so allocation never runs from an infinite state. -/
abbrev FinState (I : Type u) := { s : State I // s.Finite }

/-- **Outcomes.** Running a command from a finite state yields either a finite
final state or a fatal run-time `error`. Nontermination is the absence of an
outcome (`none`). -/
inductive Outcome (I : Type u) where
  | ok (s : FinState I)
  | error

open Classical in
/-- **Binary operator evaluation.** Integer arithmetic on integers; `add` and
`sub` also shift a pointer offset by an integer on the right; `eq` is total and
compares values structurally (so `nil = 0` is false and pointer equality
compares block and offset); `le` compares integers; `and`/`or` combine
booleans. Every other operand combination gives `nil`. -/
noncomputable def evalBinop {I : Type u} : BinOp → Value I → Value I → Value I
  | .add, .int n₁, .int n₂ => .int (n₁ + n₂)
  | .add, .ptr i n₁, .int n₂ => .ptr i (n₁ + n₂)
  | .sub, .int n₁, .int n₂ => .int (n₁ - n₂)
  | .sub, .ptr i n₁, .int n₂ => .ptr i (n₁ - n₂)
  | .mul, .int n₁, .int n₂ => .int (n₁ * n₂)
  | .eq, v₁, v₂ => if v₁ = v₂ then .bool true else .bool false
  | .le, .int n₁, .int n₂ => .bool (decide (n₁ ≤ n₂))
  | .and, .bool b₁, .bool b₂ => .bool (b₁ && b₂)
  | .or, .bool b₁, .bool b₂ => .bool (b₁ || b₂)
  | _, _, _ => .nil

/-- **Expression evaluation.** Total evaluation of an expression in a state: a
variable not in the domain of the local store gives `nil`, constants evaluate
to themselves, operators evaluate through `evalBinop`, negation needs a
boolean, and `offset` extracts the offset of a pointer (else `nil`). -/
noncomputable def evalExpr {I : Type u} : Expr → State I → Value I
  | .var x, s => (s.l x).getD .nil
  | .bool b, _ => .bool b
  | .int n, _ => .int n
  | .nil, _ => .nil
  | .binop op left right, s => evalBinop op (evalExpr left s) (evalExpr right s)
  | .not e, s => match evalExpr e s with
    | .bool b => .bool (!b)
    | _ => .nil
  | .offset e, s => match evalExpr e s with
    | .ptr _ n => .int n
    | _ => .nil

/-- **Variables of an expression.** The variables occurring in `e`. -/
def Expr.vars : Expr → Finset Var
  | .var x => {x}
  | .bool _ => ∅
  | .int _ => ∅
  | .nil => ∅
  | .binop _ left right => left.vars ∪ right.vars
  | .not e => e.vars
  | .offset e => e.vars

/-- **Local variables of a command.** The variables occurring in `c`: assigned
variables together with the variables of its expressions. -/
def Cmd.vars : Cmd → Finset Var
  | .skip => ∅
  | .seq first second => first.vars ∪ second.vars
  | .ite guard thenBranch elseBranch => guard.vars ∪ thenBranch.vars ∪ elseBranch.vars
  | .while guard body => guard.vars ∪ body.vars
  | .assign x e => insert x e.vars
  | .read x e => insert x e.vars
  | .write addr val => addr.vars ∪ val.vars
  | .alloc x e => insert x e.vars
  | .free e => e.vars

/-- **Live blocks.** The identifiers `i` with some cell `(i, n)` defined in the heap. -/
def State.blocks {I : Type u} (s : State I) : Set I :=
  { i | ∃ (n : ℤ) (v : Value I), s.m (i, n) = some v }

/-- **Identifiers occurring in a state.** The live blocks together with the
identifiers of pointers stored in the local store or in the heap. -/
def State.ids {I : Type u} (s : State I) : Set I :=
  s.blocks ∪ { i | ∃ (x : Var) (n : ℤ), s.l x = some (.ptr i n) } ∪
    { i | ∃ (p : I × ℤ) (n : ℤ), s.m p = some (.ptr i n) }

/-- **Defined local variables.** The domain of the local store. -/
def State.vars {I : Type u} (s : State I) : Set Var :=
  { x | ∃ (v : Value I), s.l x = some v }

/-- **State union.** Left-biased union on both components: each map takes the
left value on its domain and the right value elsewhere. -/
def State.union {I : Type u} (s₁ s₂ : State I) : State I :=
  ⟨fun x => (s₁.l x).or (s₂.l x), fun p => (s₁.m p).or (s₂.m p)⟩

/-- **State union notation.** `s₁ ∪ s₂` is the left-biased `State.union`. -/
instance {I : Type u} : Union (State I) where
  union := State.union

/-- **Renaming identifiers in a value.** A permutation `π` of `I` renames the
block of a pointer and fixes every other value. -/
def Value.rename {I : Type u} (π : Equiv.Perm I) : Value I → Value I
  | .ptr i n => .ptr (π i) n
  | v => v

/-- **Renaming identifiers in a state.** The cell `(i, n)` moves to `(π i, n)`
and every stored value is renamed by `π`. -/
def State.rename {I : Type u} (π : Equiv.Perm I) (s : State I) : State I :=
  ⟨fun x => (s.l x).map (Value.rename π),
    fun p => (s.m (π.symm p.1, p.2)).map (Value.rename π)⟩

/-- **Renaming notation.** `π · s` renames the identifiers of `s` by `π`. -/
instance {I : Type u} : HSMul (Equiv.Perm I) (State I) (State I) where
  hSMul := State.rename

/-- **Sequencing of outcomes.** Nontermination and `error` propagate; a final
state runs the continuation. -/
def bindOutcome {I : Type u} (g : FinState I → Option (Outcome I)) :
    Option (Outcome I) → Option (Outcome I)
  | none => none
  | some .error => some .error
  | some (.ok s) => g s

/-- **Guarded choice of outcomes.** The `true` guard takes the first outcome and
the `false` guard the second; a guard that is not a boolean gives `error`. -/
def condOutcome {I : Type u} : Value I → Option (Outcome I) → Option (Outcome I) →
    Option (Outcome I)
  | .bool true, r₁, _ => r₁
  | .bool false, _, r₂ => r₂
  | _, _, _ => some .error

/-- **One-iteration unfolding of a while loop.** With a `false` guard the state
is unchanged; with a `true` guard the body runs first and then the loop
continuation unfolds; any other guard value gives `error`. -/
noncomputable def whileUnfold {I : Type u} (e : Expr)
    (body f : FinState I → Option (Outcome I)) :
    FinState I → Option (Outcome I) :=
  fun s => condOutcome (evalExpr e s.val) (bindOutcome f (body s)) (some (.ok s))

/-- **Program approximation.** `f` approximates `g` when every outcome `f`
produces, `g` produces too. -/
def Approx {I : Type u} (f g : FinState I → Option (Outcome I)) : Prop :=
  ∀ (s : FinState I) (o : Outcome I), f s = some o → g s = some o

open Classical in
/-- **Denotational semantics of commands.** The denotation `denot c s` of a
command `c` in a finite state `s` is a finite final state, `error`, or `none`
for nontermination, characterized by one equation per command. Finiteness
preservation holds by construction: `denot` takes `FinState` and `Outcome.ok`
carries `FinState`. -/
structure CmdDenotation (I : Type u) [Countable I] [Infinite I] where
  /-- The denotation function: finite states and `error`, or `none` for divergence. -/
  denot : Cmd → FinState I → Option (Outcome I)
  /-- **`skip`.** The state is unchanged. -/
  denot_skip : ∀ (s : FinState I), denot Cmd.skip s = some (Outcome.ok s)
  /-- **Sequencing.** Run the first command, then the second on its result. -/
  denot_seq : ∀ (c₁ c₂ : Cmd) (s : FinState I),
    denot (Cmd.seq c₁ c₂) s = bindOutcome (denot c₂) (denot c₁ s)
  /-- **Conditionals.** Branch on the boolean guard; a non-boolean guard gives
  `error`. -/
  denot_if : ∀ (e : Expr) (c₁ c₂ : Cmd) (s : FinState I),
    denot (Cmd.ite e c₁ c₂) s =
      condOutcome (evalExpr e s.val) (denot c₁ s) (denot c₂ s)
  /-- **Loops are fixed points.** The loop denotation unfolds once to itself. -/
  denot_while_fp : ∀ (e : Expr) (c : Cmd),
    denot (Cmd.while e c) = whileUnfold e (denot c) (denot (Cmd.while e c))
  /-- **Loops are least fixed points.** The loop denotation approximates every
  fixed point of its unfolding. -/
  denot_while_least : ∀ (e : Expr) (c : Cmd) (f : FinState I → Option (Outcome I)),
    f = whileUnfold e (denot c) f → Approx (denot (Cmd.while e c)) f
  /-- **Assignment.** The variable takes the value of the expression. -/
  denot_assign : ∀ (x : Var) (e : Expr) (s : FinState I),
    ∃ (s' : FinState I), denot (Cmd.assign x e) s = some (Outcome.ok s') ∧
      s'.val = ⟨Function.update s.val.l x (evalExpr e s.val), s.val.m⟩
  /-- **Heap reads.** Reading through a pointer defined in the heap stores the
  loaded value in the variable. -/
  denot_read : ∀ (x : Var) (e : Expr) (s : FinState I) (i : I) (n : ℤ) (v : Value I),
    evalExpr e s.val = Value.ptr i n → s.val.m (i, n) = some v →
      ∃ (s' : FinState I), denot (Cmd.read x e) s = some (Outcome.ok s') ∧
        s'.val = ⟨Function.update s.val.l x v, s.val.m⟩
  /-- **Erroneous reads.** An address that is not a defined pointer gives
  `error`: a non-pointer address, or a pointer with no cell in the heap. -/
  denot_read_error : ∀ (x : Var) (e : Expr) (s : FinState I),
    (¬ ∃ (i : I) (n : ℤ) (v : Value I),
      evalExpr e s.val = Value.ptr i n ∧ s.val.m (i, n) = some v) →
    denot (Cmd.read x e) s = some Outcome.error
  /-- **Heap writes.** Writing through a pointer defined in the heap updates
  that cell to the value of the second expression. -/
  denot_write : ∀ (e₁ e₂ : Expr) (s : FinState I) (i : I) (n : ℤ) (v : Value I),
    evalExpr e₁ s.val = Value.ptr i n → s.val.m (i, n) = some v →
      ∃ (s' : FinState I), denot (Cmd.write e₁ e₂) s = some (Outcome.ok s') ∧
        s'.val = ⟨s.val.l,
          fun p => if p = (i, n) then some (evalExpr e₂ s.val) else s.val.m p⟩
  /-- **Erroneous writes.** An address that is not a defined pointer gives
  `error`: a non-pointer address, or a pointer with no cell in the heap. -/
  denot_write_error : ∀ (e₁ e₂ : Expr) (s : FinState I),
    (¬ ∃ (i : I) (n : ℤ), evalExpr e₁ s.val = Value.ptr i n ∧
      (∃ (v : Value I), s.val.m (i, n) = some v)) →
    denot (Cmd.write e₁ e₂) s = some Outcome.error
  /-- **Allocation.** With an integer size `n`, allocation picks an identifier
  fresh for the whole state, points the variable at offset `0` of the new block,
  and initializes cells `0 ≤ k < n` to `0` (no cells when `n ≤ 0`). -/
  denot_alloc : ∀ (x : Var) (e : Expr) (s : FinState I) (n : ℤ),
    evalExpr e s.val = Value.int n →
    ∃ (i : I), i ∉ s.val.ids ∧ ∃ (s' : FinState I),
      denot (Cmd.alloc x e) s = some (Outcome.ok s') ∧
      s'.val = ⟨Function.update s.val.l x (Value.ptr i 0),
        fun p => if p.1 = i ∧ 0 ≤ p.2 ∧ p.2 < n then some (Value.int 0)
          else s.val.m p⟩
  /-- **Erroneous allocation.** A size that is not an integer gives `error`. -/
  denot_alloc_error : ∀ (x : Var) (e : Expr) (s : FinState I),
    (∀ (n : ℤ), evalExpr e s.val ≠ Value.int n) →
    denot (Cmd.alloc x e) s = some Outcome.error
  /-- **Deallocation.** Freeing a pointer `(i, 0)` with `i` a live block makes
  every cell of block `i` undefined. Liveness needs some defined cell of the
  block, at any offset. -/
  denot_free : ∀ (e : Expr) (s : FinState I) (i : I) (n : ℤ) (v : Value I),
    evalExpr e s.val = Value.ptr i 0 → s.val.m (i, n) = some v →
      ∃ (s' : FinState I), denot (Cmd.free e) s = some (Outcome.ok s') ∧
        s'.val = ⟨s.val.l, fun p => if p.1 = i then none else s.val.m p⟩
  /-- **Erroneous deallocation.** Anything but a zero-offset pointer into a
  live block gives `error`. -/
  denot_free_error : ∀ (e : Expr) (s : FinState I),
    (¬ ∃ (i : I), evalExpr e s.val = Value.ptr i 0 ∧
      (∃ (n : ℤ) (v : Value I), s.val.m (i, n) = some v)) →
    denot (Cmd.free e) s = some Outcome.error

/-- **Denotational semantics of the memory-safe language.** Over a countably
infinite set `I` of block identifiers, commands denote partial maps from finite
states (a local store and a heap, both finite partial maps, packaged as
`FinState`) to outcomes: a finite final state, `error`, or nontermination.
Reads and writes through undefined cells, deallocation outside live blocks at
offset zero, non-boolean guards, non-pointer addresses and non-integer
allocation sizes give `error`; allocation picks an identifier fresh for the
whole state and initializes the new block to `0` (A. Azevedo de Amorim,
C. Hriţcu and B. C. Pierce, "The meaning of memory safety", POST 2018,
arXiv:1705.07354v3, Section 2 and Appendix). -/
public def_wanted memorySafeDenotation (I : Type u) [Countable I] [Infinite I] :
    CmdDenotation I

end Cslib.MemorySafety
