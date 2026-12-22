/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.WellFounded
public import Mathlib.Data.Finset.Range
public import Mathlib.Order.Monotone.Basic
import Mathlib.Order.OrderIsoNat
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Set.Finite.Basic

public section

namespace WantedExt.ComputerScience.SizeChangeTermination

universe u v w

/-- First-order expressions with a fixed parameter context. -/
inductive Expr {F : Type v} {Op : Type w} (arity : F → ℕ) (opArity : Op → ℕ)
    (n : ℕ) where
  | param (i : Fin n)
  | cond (test yes no : Expr arity opArity n)
  | primitive (op : Op) (args : Fin (opArity op) → Expr arity opArity n)
  | call (label : ℕ) (callee : F) (args : Fin (arity callee) → Expr arity opArity n)

/-- Function definitions indexed in declaration order; function `0` is the entry point.
Primitive operations always terminate, returning `some v` or the error outcome `none`.
Tests return `none` for non-Boolean values. -/
structure Program (V : Type u) (Op : Type v) (k : ℕ) where
  /-- **Function arities.**
The number of formal parameters determines the argument positions of each call.

Source: Neergaard, [§2, Definition 2.1](https://www.cs.brandeis.edu/~cs117a/size-change-termination.pdf#page=4). -/
  arity : Fin (k + 1) → ℕ
  /-- **Primitive arities.**
Every primitive symbol takes a fixed finite number of arguments.

Source: Neergaard, [§2, Definition 2.1](https://www.cs.brandeis.edu/~cs117a/size-change-termination.pdf#page=4). -/
  opArity : Op → ℕ
  /-- **Primitive value operation.**
A primitive operation returns a value or signals an error on the supplied arguments.

Source: Neergaard, [§2, Definition 2.1 and equation (1)](https://www.cs.brandeis.edu/~cs117a/size-change-termination.pdf#page=4). -/
  primitive : (op : Op) → (Fin (opArity op) → V) → Option V
  /-- **Boolean test on values.**
A test produces a Boolean answer or an error if the value is not a Boolean.

Source: Neergaard, [§2, equation (1)](https://www.cs.brandeis.edu/~cs117a/size-change-termination.pdf#page=4). -/
  test : V → Option Bool
  /-- **Body of a first-order function.**
Its parameter occurrences refer to positions in the argument tuple of that function.

Source: Neergaard, [§2, Definition 2.1](https://www.cs.brandeis.edu/~cs117a/size-change-termination.pdf#page=4). -/
  body : (f : Fin (k + 1)) → Expr arity opArity (arity f)

/-- The inductive evaluation relation records only successful terminating evaluations;
an error outcome or divergence supplies no result in `V`. -/
inductive Evaluates {V : Type u} {Op : Type v} {k : ℕ} (P : Program V Op k) :
    {n : ℕ} → (Fin n → V) → Expr P.arity P.opArity n → V → Prop where
  | param {n : ℕ} (env : Fin n → V) (i : Fin n) :
      Evaluates P env (.param i) (env i)
  | yes {n : ℕ} {env : Fin n → V} {a b c : Expr P.arity P.opArity n} {t x : V}
      (ha : Evaluates P env a t) (ht : P.test t = some true) (hb : Evaluates P env b x) :
      Evaluates P env (.cond a b c) x
  | no {n : ℕ} {env : Fin n → V} {a b c : Expr P.arity P.opArity n} {t x : V}
      (ha : Evaluates P env a t) (ht : P.test t = some false) (hc : Evaluates P env c x) :
      Evaluates P env (.cond a b c) x
  | primitive {n : ℕ} {env : Fin n → V} (op : Op)
      (args : Fin (P.opArity op) → Expr P.arity P.opArity n)
      (values : Fin (P.opArity op) → V) {x : V}
      (h : ∀ i, Evaluates P env (args i) (values i))
      (hop : P.primitive op values = some x) :
      Evaluates P env (.primitive op args) x
  | call {n : ℕ} {env : Fin n → V} (label : ℕ) (g : Fin (k + 1))
      (args : Fin (P.arity g) → Expr P.arity P.opArity n)
      (values : Fin (P.arity g) → V) {x : V}
      (hargs : ∀ i, Evaluates P env (args i) (values i))
      (hbody : Evaluates P values (P.body g) x) :
      Evaluates P env (.call label g args) x

/-- A labelled call occurs as a node of an expression, including inside call arguments. -/
inductive ContainsCall {F : Type u} {Op : Type v} {arity : F → ℕ}
    {opArity : Op → ℕ} {n : ℕ} (label : ℕ) (g : F)
    (args : Fin (arity g) → Expr arity opArity n) : Expr arity opArity n → Prop where
  | here : ContainsCall label g args (.call label g args)
  | condTest {a b c : Expr arity opArity n} (h : ContainsCall label g args a) :
      ContainsCall label g args (.cond a b c)
  | condYes {a b c : Expr arity opArity n} (h : ContainsCall label g args b) :
      ContainsCall label g args (.cond a b c)
  | condNo {a b c : Expr arity opArity n} (h : ContainsCall label g args c) :
      ContainsCall label g args (.cond a b c)
  | primitive (op : Op) (es : Fin (opArity op) → Expr arity opArity n)
      (i : Fin (opArity op)) (h : ContainsCall label g args (es i)) :
      ContainsCall label g args (.primitive op es)
  | argument (c : ℕ) (f : F) (es : Fin (arity f) → Expr arity opArity n)
      (i : Fin (arity f)) (h : ContainsCall label g args (es i)) :
      ContainsCall label g args (.call c f es)

/-- A syntactic call, with its containing function and actual argument expressions. -/
structure Call {V : Type u} {Op : Type v} {k : ℕ} (P : Program V Op k) where
  /-- **Enclosing function of a call.**
The actual argument expressions refer to this function’s formal parameters.

Source: Neergaard, [§3, Definition 3.2](https://www.cs.brandeis.edu/~cs117a/size-change-termination.pdf#page=6). -/
  caller : Fin (k + 1)
  /-- **Called function.**
The arguments of the call supply the next environment for this function.

Source: Neergaard, [§3, Definitions 3.1–3.2](https://www.cs.brandeis.edu/~cs117a/size-change-termination.pdf#page=6). -/
  callee : Fin (k + 1)
  /-- **Call-site label.**
The natural-number label is recorded with the caller, callee and argument expressions.

Source: Neergaard, [§3, Definition 3.2](https://www.cs.brandeis.edu/~cs117a/size-change-termination.pdf#page=6). -/
  label : ℕ
  /-- **Actual argument expressions.**
There is one expression for each parameter of the called function.

Source: Neergaard, [§3, Definition 3.1](https://www.cs.brandeis.edu/~cs117a/size-change-termination.pdf#page=6). -/
  args : Fin (P.arity callee) → Expr P.arity P.opArity (P.arity caller)
  occurs : ContainsCall label callee args (P.body caller)

/-- The two size-change edge labels. -/
inductive Change where
  | strict
  | weak

/-- A labelled bipartite graph from the caller's parameters to the callee's parameters. -/
structure Graph {V : Type u} {Op : Type v} {k : ℕ} (P : Program V Op k)
    (f g : Fin (k + 1)) where
  /-- **Labeled parameter edge.**
A caller-to-callee pair has a strict, weak, or absent edge.

Source: Neergaard, [§3, Definition 3.4](https://www.cs.brandeis.edu/~cs117a/size-change-termination.pdf#page=7). -/
  edge : Fin (P.arity f) → Fin (P.arity g) → Option Change

/-- A parameter together with the function to which it belongs. -/
abbrev Parameter {V : Type u} {Op : Type v} {k : ℕ} (P : Program V Op k) :=
  Σ f : Fin (k + 1), Fin (P.arity f)

/-- A size-change graph retaining its source and target functions. -/
abbrev AnyGraph {V : Type u} {Op : Type v} {k : ℕ} (P : Program V Op k) :=
  Σ f : Fin (k + 1), Σ g : Fin (k + 1), Graph P f g

/-- Incidence of a labelled edge, with source and target parameter types checked. -/
@[expose] def HasEdge {V : Type u} {Op : Type v} {k : ℕ} {P : Program V Op k}
    (G : AnyGraph P) (p q : Parameter P) (b : Change) : Prop :=
  ∃ i j, p = ⟨G.1, i⟩ ∧ q = ⟨G.2.1, j⟩ ∧ G.2.2.edge i j = some b

/-- Finite and infinite words. -/
inductive Word (α : Type u) where
  | finite (letters : List α)
  | infinite (letters : ℕ → α)

/-- The letter at a position, absent beyond the end of a finite word. -/
@[expose] def Word.get? {α : Type u} (xs : Word α) (n : ℕ) : Option α :=
  match xs with
  | .finite ys => ys[n]?
  | .infinite ys => some (ys n)

/-- Apply a function to each letter without changing word length. -/
@[expose] def Word.map {α : Type u} {β : Type v} (f : α → β) (xs : Word α) : Word β :=
  match xs with
  | .finite ys => .finite (ys.map f)
  | .infinite ys => .infinite (fun n => f (ys n))

/-- Vertices at a multipath position include the target of its preceding graph. -/
@[expose] def AtPosition {V : Type u} {Op : Type v} {k : ℕ} {P : Program V Op k}
    (M : Word (AnyGraph P)) (n : ℕ) (p : Parameter P) : Prop :=
  (∃ G, M.get? n = some G ∧ p.1 = G.1) ∨
    ∃ j G, n = j + 1 ∧ M.get? j = some G ∧ p.1 = G.2.1

/-- The size-change notions for a program `P` and a value relation `r`, each fixed by its law:
`weak x y` holds exactly when `r x y` or `x = y`; `flow` holds the finite and infinite words of
calls in which each call's callee is the next call's caller and the first call, if any, is made
from function `0`, and `flowOmega` holds its infinite members; `safe c G` holds exactly when, for
every argument assignment `env` of the caller of `c` and every successful value `x` of the `j`-th
argument of `c`, an edge of `G` from `i` to `j` labelled `strict` gives `r x (env i)` and one
labelled `weak` gives `weak x (env i)`; `multipath graphs` replaces each call of a word by its
graph in `graphs`; `thread M start` holds of the nonempty words of parameters whose `n`-th letter
lies at position `start + n` of `M` and whose consecutive letters are joined by an edge of the
graph at that position; `descOmega graphs` holds the members of `flowOmega` whose multipath has an
infinite thread, starting at some position, with infinitely many `strict` edges; and
`sizeChangeTerminating graphs hsafe` holds exactly when `flowOmega = descOmega graphs`. -/
structure Definitions {V : Type u} {Op : Type v} {k : ℕ} (P : Program V Op k)
    (r : V → V → Prop) where
  /-- **Weak decrease of values.**
The next value is strictly smaller than or equal to the previous value.

Source: Neergaard, [§3, Definitions 3.4–3.6](https://www.cs.brandeis.edu/~cs117a/size-change-termination.pdf#page=7). -/
  weak : V → V → Prop
  weak_spec : ∀ x y, weak x y ↔ r x y ∨ x = y
  /-- **Syntactic call flow.**
Calls form a path from the entry; each next caller is the preceding callee.

Source: Neergaard, [§3, Definitions 3.2–3.3](https://www.cs.brandeis.edu/~cs117a/size-change-termination.pdf#page=6). -/
  flow : Set (Word (Call P))
  flow_finite : ∀ cs, Word.finite cs ∈ flow ↔
    ∃ f₀ : Fin (k + 1), f₀ = 0 ∧
      List.IsChain (fun c d => c.callee = d.caller) cs ∧
        ∀ c, cs.head? = some c → c.caller = f₀
  flow_infinite : ∀ cs, Word.infinite cs ∈ flow ↔
    (cs 0).caller = 0 ∧ ∀ n, (cs n).callee = (cs (n + 1)).caller
  /-- **Infinite call flow.**
These are the infinite members of the syntactic call flow.

Source: Neergaard, [§4, Definition 4.1](https://www.cs.brandeis.edu/~cs117a/size-change-termination.pdf#page=10). -/
  flowOmega : Set (ℕ → Call P)
  flowOmega_spec : ∀ cs, cs ∈ flowOmega ↔ Word.infinite cs ∈ flow
  /-- **Safe graph at a call.**
Every edge label must hold of the source value and the successfully evaluated argument.

Source: Neergaard, [§3, Definition 3.6](https://www.cs.brandeis.edu/~cs117a/size-change-termination.pdf#page=8). -/
  safe : (c : Call P) → Graph P c.caller c.callee → Prop
  safe_spec : ∀ c G, safe c G ↔
    ∀ (env : Fin (P.arity c.caller) → V) i j x,
      Evaluates P env (c.args j) x →
        (G.edge i j = some .strict → r x (env i)) ∧
        (G.edge i j = some .weak → weak x (env i))
  /-- **Graph word of a call flow.**
Replace each call by its graph without changing the order of the calls.

Source: Neergaard, [§3, Definition 3.4](https://www.cs.brandeis.edu/~cs117a/size-change-termination.pdf#page=7). -/
  multipath : ((c : Call P) → Graph P c.caller c.callee) →
    Word (Call P) → Word (AnyGraph P)
  multipath_spec : ∀ graphs cs,
    multipath graphs cs = Word.map (fun c => ⟨c.caller, c.callee, graphs c⟩) cs
  /-- **Thread through successive size-change graphs.**
Consecutive parameters in the thread are joined by edges at consecutive positions.

Source: Neergaard, [§3, Definition 3.4](https://www.cs.brandeis.edu/~cs117a/size-change-termination.pdf#page=7). -/
  thread : Word (AnyGraph P) → ℕ → Word (Parameter P) → Prop
  thread_spec : ∀ M start ps, thread M start ps ↔
    (∃ p, ps.get? 0 = some p) ∧
    (∀ n p, ps.get? n = some p → AtPosition M (start + n) p) ∧
    ∀ n p q, ps.get? n = some p → ps.get? (n + 1) = some q →
      ∃ G b, M.get? (start + n) = some G ∧ HasEdge G p q b
  /-- **Infinite flows with a descending thread.**
After some finite prefix one infinite thread has infinitely many strict edges.

Source: Neergaard, [§4, Definition 4.1](https://www.cs.brandeis.edu/~cs117a/size-change-termination.pdf#page=10). -/
  descOmega : ((c : Call P) → Graph P c.caller c.callee) → Set (ℕ → Call P)
  descOmega_spec : ∀ graphs cs, cs ∈ descOmega graphs ↔
    cs ∈ flowOmega ∧ ∃ (start : ℕ) (ps : ℕ → Parameter P),
      thread (multipath graphs (.infinite cs)) start (.infinite ps) ∧
      Set.Infinite {n | ∃ G, (multipath graphs (.infinite cs)).get? (start + n) = some G ∧
        HasEdge G (ps n) (ps (n + 1)) .strict}
  /-- **Size-change termination criterion.**
For a safe graph assignment every infinite flow must have a descending thread.

Source: Neergaard, [§4, Definition 4.5](https://www.cs.brandeis.edu/~cs117a/size-change-termination.pdf#page=11). -/
  sizeChangeTerminating : (graphs : (c : Call P) → Graph P c.caller c.callee) →
    (∀ c, safe c (graphs c)) → Prop
  sizeChangeTerminating_spec : ∀ graphs hsafe,
    sizeChangeTerminating graphs hsafe ↔ flowOmega = descOmega graphs


/-- **Size-change graphs and size-change termination.** Construct the definitions for a
finite list of first-order function definitions, with the first function as entry point,
parameters, conditionals, terminating primitive operations and labelled calls. In Definition
2.1 and equation (1), primitives may return `Err`, and non-Boolean tests give `Err`: here
`Program.primitive` and `Program.test` return `Option`, with `none` representing `Err`
outside the value type `V`. `Evaluates` records only successful evaluations, propagating
errors by the absence of a successful result. Values have the well-founded strict order `r`;
weak decrease is strict decrease or equality. Graph safety in Definition 3.6 quantifies over
every caller argument assignment and every successful evaluation of a callee argument
expression; an argument that errors or diverges imposes no safety constraint.
Finite and infinite call flow respects caller/callee incidence.
The empty finite word is the zero-call path rooted at the entry function.
Multipaths use the chosen graphs, and finite or infinite threads follow consecutive edges,
possibly after a prefix. Infinite descent requires infinitely many strict edges on one
infinite thread. For any graph assignment safe at every call, size-change termination is
exactly `flowOmega = descOmega graphs`.

Source: P. M. Neergaard, *The Size-Change Principle of Termination*, Brandeis lecture notes,
§2 Definition 2.1; §3 Definitions 3.2, 3.4, 3.6; §4 Definitions 4.1, 4.5,
https://www.cs.brandeis.edu/~cs117a/size-change-termination.pdf,
following C. S. Lee, N. D. Jones and A. M. Ben-Amram, POPL 2001.
The finite nonempty function list is represented by `Fin (k + 1)` in list order. -/
def size_change_termination_definitions {V : Type u} {Op : Type v} {k : ℕ}
    (P : Program V Op k) (r : V → V → Prop) (htrans : ∀ x y z, r x y → r y z → r x z)
    (hwf : WellFounded r) : Definitions P r := by
  letI : IsStrictOrder V r := { irrefl := hwf.irrefl.irrefl, trans := htrans }
  let weak (x y : V) := (partialOrderOfSO r).le x y
  let flow : Set (Word (Call P)) := {cs | match cs with
    | .finite xs => ∃ f₀ : Fin (k + 1), f₀ = 0 ∧
        List.IsChain (fun c d : Call P => c.callee = d.caller) xs ∧
          ∀ c, xs.head? = some c → c.caller = f₀
    | .infinite xs => (xs 0).caller = 0 ∧ ∀ n, (xs n).callee = (xs (n + 1)).caller}
  let omegaFlow : Set (ℕ → Call P) := {xs | Word.infinite xs ∈ flow}
  let safe (c : Call P) (G : Graph P c.caller c.callee) :=
    ∀ (env : Fin (P.arity c.caller) → V) i j x, Evaluates P env (c.args j) x →
      (G.edge i j = some .strict → r x (env i)) ∧ (G.edge i j = some .weak → weak x (env i))
  let mp (graphs : (c : Call P) → Graph P c.caller c.callee) :=
    Word.map (fun c : Call P => (⟨c.caller, c.callee, graphs c⟩ : AnyGraph P))
  let thread (M : Word (AnyGraph P)) (start : ℕ) (ps : Word (Parameter P)) :=
    (∃ p, ps.get? 0 = some p) ∧ (∀ n p, ps.get? n = some p → AtPosition M (start + n) p) ∧
      ∀ n p q, ps.get? n = some p → ps.get? (n + 1) = some q →
        ∃ G b, M.get? (start + n) = some G ∧ HasEdge G p q b
  let desc (graphs : (c : Call P) → Graph P c.caller c.callee) : Set (ℕ → Call P) := {cs |
    cs ∈ omegaFlow ∧ ∃ (start : ℕ) (ps : ℕ → Parameter P),
      thread (mp graphs (.infinite cs)) start (.infinite ps) ∧
      Set.Infinite {n | ∃ G, (mp graphs (.infinite cs)).get? (start + n) = some G ∧
        HasEdge G (ps n) (ps (n + 1)) .strict}}
  exact { weak, weak_spec := fun _ _ => or_comm, flow, flow_finite := fun _ => Iff.rfl,
          flow_infinite := fun _ => Iff.rfl, flowOmega := omegaFlow,
          flowOmega_spec := fun _ => Iff.rfl,
          safe, safe_spec := fun _ _ => Iff.rfl, multipath := mp,
          multipath_spec := fun _ _ => rfl, thread, thread_spec := fun _ _ _ => Iff.rfl,
          descOmega := desc, descOmega_spec := fun _ _ => Iff.rfl,
          sizeChangeTerminating := fun graphs _ => omegaFlow = desc graphs,
          sizeChangeTerminating_spec := fun _ _ => Iff.rfl }

-- The original graph links use this spelling.
attribute [nolint defsWithUnderscore] size_change_termination_definitions

end WantedExt.ComputerScience.SizeChangeTermination

namespace Cslib.Languages.SizeChange

universe u v

open WantedExt.ComputerScience.SizeChangeTermination

variable {V : Type u} {Op : Type v} {k : ℕ} {P : Program V Op k} {r : V → V → Prop}

/-- **Realization of a sequence of calls by parameter values.** At each position the actual
arguments of the call evaluate successfully in the current environment to the recorded next
callee values. Values are indexed by program parameters; coordinates outside the active
function are not inspected. Syntactic call flow is a separate condition.

Source: Neergaard, [*The Size-Change Principle of Termination*, Definition 3.1, p. 6](https://www.cs.brandeis.edu/~cs117a/size-change-termination.pdf#page=6),
for transitions obtained from successful argument evaluations. -/
@[expose] def Realizes (cs : ℕ → Call P) (values : ℕ → Parameter P → V) : Prop :=
  ∀ t j, Evaluates P (fun i => values t ⟨(cs t).caller, i⟩) ((cs t).args j)
    (values (t + 1) ⟨(cs t).callee, j⟩)

private theorem eventually_constant (tr : ∀ x y z, r x y → r y z → r x z) (wf : WellFounded r)
    (v : ℕ → V) (step : ∀ t, r (v (t + 1)) (v t) ∨ v (t + 1) = v t) :
    ∃ t, ∀ j ≥ t, v j = v t := by
  let _ : IsStrictOrder V r := { irrefl := wf.irrefl.irrefl, trans := tr }
  let _ : PartialOrder V := partialOrderOfSO r
  let _ : WellFoundedLT V := wf
  have mono : Antitone v := antitone_nat_of_succ_le fun t => (step t).symm
  obtain ⟨t, ht⟩ := WellFoundedLT.antitone_chain_condition mono
  exact ⟨t, fun j hj => (ht j hj).symm⟩

/-- **A realized thread has only finitely many strict edges.** Let strict decrease be a transitive,
well-founded relation. Choose safe graphs and values realizing an infinite sequence of calls.
Every infinite thread, from any start position, eventually has constant value and has only
finitely many strictly descending edges. This concerns one thread, not all edges of the multipath.

Source: Neergaard, [Lemma 3.7 and proof of Theorem 4.2, pp. 9–11](https://www.cs.brandeis.edu/~cs117a/size-change-termination.pdf#page=9),
for propagation of safe labels to concrete values and the well-founded descent contradiction.
Eventual constancy of the concrete thread is made explicit here. -/
theorem thread_eventually_constant (D : Definitions P r) (tr : ∀ x y z, r x y → r y z → r x z)
    (wf : WellFounded r) (graphs : (c : Call P) → Graph P c.caller c.callee)
    (safe : ∀ c, D.safe c (graphs c)) (cs : ℕ → Call P) (values : ℕ → Parameter P → V)
    (run : Realizes cs values) (start : ℕ) (ps : ℕ → Parameter P)
    (path : D.thread (D.multipath graphs (.infinite cs)) start (.infinite ps)) :
    (∃ t, ∀ j ≥ t, values (start + j) (ps j) = values (start + t) (ps t)) ∧
      Set.Finite {n | ∃ G, (D.multipath graphs (.infinite cs)).get? (start + n) = some G ∧
        HasEdge G (ps n) (ps (n + 1)) .strict} := by
  let v n := values (start + n) (ps n)
  have follow (n G b) (eq : (D.multipath graphs (.infinite cs)).get? (start + n) = some G)
      (edge : HasEdge G (ps n) (ps (n + 1)) b) :
      (b = .strict → r (v (n + 1)) (v n)) ∧ (b = .weak → D.weak (v (n + 1)) (v n)) := by
    rw [D.multipath_spec] at eq
    change some (⟨_, _, graphs (cs (start + n))⟩ : AnyGraph P) = some G at eq
    obtain rfl := Option.some.inj eq
    obtain ⟨i, j, pi, pj, label⟩ := edge
    have ok := (D.safe_spec _ _).mp (safe (cs (start + n))) _ i j _ (run (start + n) j)
    dsimp only [v]; rw [pi, pj]; exact ⟨fun e => ok.1 (label.trans (congrArg some e)),
      fun e => ok.2 (label.trans (congrArg some e))⟩
  have step (n) : r (v (n + 1)) (v n) ∨ v (n + 1) = v n := by
    obtain ⟨G, b, eq, edge⟩ := ((D.thread_spec _ _ _).mp path).2.2 n _ _ rfl rfl
    cases b with
    | strict => exact Or.inl ((follow n G _ eq edge).1 rfl)
    | weak => exact (D.weak_spec _ _).mp ((follow n G _ eq edge).2 rfl)
  obtain ⟨t, stop⟩ := eventually_constant tr wf v step
  refine ⟨⟨t, stop⟩, (Finset.range t).finite_toSet.subset ?_⟩
  intro n hn
  obtain ⟨G, heq, edge⟩ := hn
  change n ∈ Finset.range t; rw [Finset.mem_range]; by_contra! late
  have down := (follow n G .strict heq edge).1 rfl
  rw [stop _ (by omega), stop _ late] at down
  exact wf.irrefl.irrefl _ down

/-- **Size-change termination rules out a realized infinite call flow.** For a transitive,
well-founded strict order, suppose every infinite call flow from the entry contains one thread
with infinitely many strict edges in the safe graphs. No such flow can have successful argument
values at every step. This does not turn absence of a successful
result into divergence: the evaluation relation also omits primitive and test errors.

Source: Neergaard, [§4, proof of Theorem 4.2 and Definition 4.5, pp. 10–11](https://www.cs.brandeis.edu/~cs117a/size-change-termination.pdf#page=10),
for the contradiction on a realized infinite call sequence. The separate extraction of a
call sequence from nontermination (Lemmas 4.3–4.4) is not asserted here. -/
theorem not_realizes_of_sizeChangeTerminating (D : Definitions P r)
    (tr : ∀ x y z, r x y → r y z → r x z) (wf : WellFounded r)
    (graphs : (c : Call P) → Graph P c.caller c.callee) (safe : ∀ c, D.safe c (graphs c))
    (sct : D.sizeChangeTerminating graphs safe) (cs : ℕ → Call P) (flow : cs ∈ D.flowOmega)
    (values : ℕ → Parameter P → V) : ¬ Realizes cs values := by
  rw [(D.sizeChangeTerminating_spec _ _).mp sct] at flow
  obtain ⟨_, start, ps, path, inf⟩ := (D.descOmega_spec _ _).mp flow
  intro run
  exact inf (thread_eventually_constant D tr wf graphs safe cs values run start ps path).2

end Cslib.Languages.SizeChange
