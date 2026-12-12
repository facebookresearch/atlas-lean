/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.CNF.Semantics
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.EquivFin

/-!
# OBDD-based proof systems

A binary decision diagram on the variables `x₀, …, x_{n-1}` is a directed acyclic graph with one
source (`GraphBDD`): its sinks are labelled by the constants `0` and `1`, and every other vertex is
labelled by a variable and has one outgoing edge labelled `0` and one labelled `1`. Its size is its
number of vertices, so shared subdiagrams count once. It computes the Boolean function whose value
at an assignment is the label of the sink that the path from the source following the assignment
reaches (`GraphBDD.Reaches`, `GraphBDD.value`). For a permutation `π` of the variables it is a
`π`-OBDD (`GraphBDD.IsOrdered`) when the variables tested along every path occur at most once and in
the order `π`.

An OBDD proof (`Proof`, `Proof.IsRefutation`) of a CNF formula `φ` is a sequence of OBDDs
`D₁, …, D_t` with orders `π₁, …, π_t`: each line represents a clause of `φ` or follows from
earlier lines by join, weakening or reordering, as the allowed rules (`Rules`) permit, and the
last line represents the constant false function. Its size is the sum of the sizes of its lines
(`Proof.size`), and it is tree-like when every line is used as a premise at most once
(`Proof.IsTreeLike`). OBDD proofs are sound: a formula with one is unsatisfiable
(`Proof.IsRefutation.not_cnfSat`).

The tree-form diagrams `Cslib.Logic.LegacyPL.BDD` unfold shared subdiagrams, so their size counts
the unfolding; the diagrams here keep the graph, whose number of vertices is the size the proof
systems count.

## References

* S. Buss, D. Itsykson, A. Knop and D. Sokolov, *Reordering Rule Makes OBDD Proof Systems
  Stronger*, 33rd Computational Complexity Conference (CCC 2018), LIPIcs 102, 2018,
  doi:10.4230/LIPIcs.CCC.2018.16, Sections 2.1 and 2.2.3.
-/

@[expose] public section

namespace Cslib.Logic.LegacyPL.OBDDProof

/-- **Label of a vertex of a binary decision diagram.** In a diagram on the variables
$x_0, \dots, x_{n-1}$ with vertices $0, \dots, N - 1$, a vertex is either a sink labelled by a
constant $b \in \{0, 1\}$, or a vertex labelled by a variable $x$ with its outgoing edge labelled
$0$ to the vertex `lo` and its outgoing edge labelled $1$ to the vertex `hi` (the two edges may
end at the same vertex). -/
inductive Vertex (n N : ℕ) where
  /-- A sink labelled by the constant `b`. -/
  | sink (b : Bool)
  /-- A vertex labelled by the variable `x`, with its `0`-edge to `lo` and its `1`-edge to `hi`. -/
  | test (x : Fin n) (lo hi : Fin N)
  deriving DecidableEq

/-- **Edges of a binary decision diagram.** For a labelling of the vertices $0, \dots, N - 1$,
there is an edge from $u$ to $w$ when $u$ is labelled by a variable and $w$ is the end of its
$0$-edge or of its $1$-edge. -/
def Edge {n N : ℕ} (label : Fin N → Vertex n N) (u w : Fin N) : Prop :=
  ∃ x lo hi, label u = .test x lo hi ∧ (w = lo ∨ w = hi)

/-- **Binary decision diagram.** A binary decision diagram on the variables
$x_0, \dots, x_{n-1}$ is a finite directed acyclic graph with one source: its vertices are
$0, \dots, N - 1$, each labelled as a sink with a constant $0$ or $1$ or as a vertex with a
variable and two outgoing edges labelled $0$ and $1$ (`Vertex`); no directed path returns to its
start; and the source is the only vertex with no incoming edge.

Source: S. Buss, D. Itsykson, A. Knop and D. Sokolov, *Reordering Rule Makes OBDD Proof Systems
Stronger*, CCC 2018, Section 2.1. -/
structure GraphBDD (n : ℕ) where
  /-- The number of vertices. -/
  size : ℕ
  /-- The label of each vertex. -/
  label : Fin size → Vertex n size
  /-- The source. -/
  source : Fin size
  /-- No directed path returns to its start. -/
  acyclic : ∀ v, ¬ Relation.TransGen (Edge label) v v
  /-- The source is the only vertex with no incoming edge. -/
  source_iff : ∀ v, (∀ u, ¬ Edge label u v) ↔ v = source

namespace GraphBDD

variable {n : ℕ} (D : GraphBDD n)

/-- **Evaluation path of a binary decision diagram.** For an assignment
$\sigma : \{x_0, \dots, x_{n-1}\} \to \{0, 1\}$, the path from a vertex $v$ that follows, at each
vertex labelled by a variable $x$, the edge labelled $\sigma(x)$ reaches a sink labelled $b$:
`D.Reaches σ v b`. -/
inductive Reaches (σ : Fin n → Bool) : Fin D.size → Bool → Prop
  /-- A sink labelled `b` reaches `b`. -/
  | sink {v : Fin D.size} {b : Bool} : D.label v = .sink b → Reaches σ v b
  /-- A vertex labelled `x` reaches what the end of its `σ x`-edge reaches. -/
  | test {v : Fin D.size} {x : Fin n} {lo hi : Fin D.size} {b : Bool} :
      D.label v = .test x lo hi → Reaches σ (if σ x then hi else lo) b → Reaches σ v b

open Classical in
/-- **Function of a binary decision diagram.** The value of the diagram $D$ at an assignment
$\sigma$ is the label of the sink that the path from the source following $\sigma$ reaches
(`reaches_value`): it is $1$ exactly when that sink is labelled $1$.

Source: S. Buss, D. Itsykson, A. Knop and D. Sokolov, *Reordering Rule Makes OBDD Proof Systems
Stronger*, CCC 2018, Section 2.1. -/
noncomputable def value (σ : Fin n → Bool) : Bool :=
  decide (D.Reaches σ D.source true)

/-- **Ordered binary decision diagram.** For a permutation $\pi$ of the variables, $D$ is a
$\pi$-OBDD when, whenever a vertex labelled $x$ has a nonempty directed path to a vertex labelled
$y$, the position $\pi^{-1}(x)$ of $x$ is smaller than the position $\pi^{-1}(y)$ of $y$. So on
every path every variable occurs at most once, and $x_{\pi(i)}$ never occurs before $x_{\pi(j)}$
when $i > j$.

Source: S. Buss, D. Itsykson, A. Knop and D. Sokolov, *Reordering Rule Makes OBDD Proof Systems
Stronger*, CCC 2018, Section 2.1. -/
def IsOrdered (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ (u v : Fin D.size) (x y : Fin n) (lo hi lo' hi' : Fin D.size),
    Relation.TransGen (Edge D.label) u v → D.label u = .test x lo hi →
      D.label v = .test y lo' hi' → π.symm x < π.symm y

/-- **The evaluation path ends at one sink.** For every assignment and every vertex, the
evaluation path reaches at most one constant. -/
theorem reaches_unique {σ : Fin n → Bool} {v : Fin D.size} {b b' : Bool}
    (h : D.Reaches σ v b) (h' : D.Reaches σ v b') : b = b' := by
  induction h with
  | sink hl =>
    cases h' with
    | sink hl' => simpa [hl] using hl'
    | test hl' _ => simp [hl] at hl'
  | test hl _ ih =>
    cases h' with
    | sink hl' => simp [hl] at hl'
    | test hl' hb' =>
      rw [hl] at hl'
      cases hl'
      exact ih hb'

/-- **The evaluation path reaches a sink.** For every assignment and every vertex, the evaluation
path reaches some constant: the graph is finite and acyclic. -/
theorem exists_reaches (σ : Fin n → Bool) (v : Fin D.size) : ∃ b, D.Reaches σ v b := by
  let r : Fin D.size → Fin D.size → Prop := fun w u => Relation.TransGen (Edge D.label) u w
  have : IsTrans (Fin D.size) r := ⟨fun _ _ _ hab hbc => hbc.trans hab⟩
  have : Std.Irrefl r := ⟨fun a => D.acyclic a⟩
  induction v using (Finite.wellFounded_of_trans_of_irrefl r).induction with
  | _ u ih =>
    cases hl : D.label u with
    | sink b => exact ⟨b, .sink hl⟩
    | test x lo hi =>
      obtain ⟨b, hb⟩ := ih (if σ x then hi else lo)
        (Relation.TransGen.single ⟨x, lo, hi, hl, by split <;> simp⟩)
      exact ⟨b, .test hl hb⟩

/-- **The value is the label of the sink reached.** For every assignment $\sigma$, the
evaluation path from the source of $D$ reaches the constant $D(\sigma)$. -/
theorem reaches_value (σ : Fin n → Bool) : D.Reaches σ D.source (D.value σ) := by
  classical
  obtain ⟨b, hb⟩ := D.exists_reaches σ D.source
  cases b with
  | true => simp [value, hb]
  | false =>
    have : ¬ D.Reaches σ D.source true := fun ht => by
      cases D.reaches_unique hb ht
    simpa [value, this] using hb

/-- **The value is the label of any sink reached.** If the evaluation path from the source of $D$
under $\sigma$ reaches the constant $b$, then $D(\sigma) = b$. -/
theorem value_eq_of_reaches {σ : Fin n → Bool} {b : Bool} (h : D.Reaches σ D.source b) :
    D.value σ = b :=
  D.reaches_unique (D.reaches_value σ) h

end GraphBDD

/-- **Extension of an assignment.** An assignment $\sigma$ of the variables
$x_0, \dots, x_{n-1}$, extended to all variables of `ℕ` by the value $0$ (false) at $x_i$ for
$i \ge n$. -/
def extend {n : ℕ} (σ : Fin n → Bool) (i : ℕ) : Bool :=
  if h : i < n then σ ⟨i, h⟩ else false

open Classical in
/-- **Function of a clause.** The value of a CNF clause $C$ at an assignment $\sigma$ of the
variables $x_0, \dots, x_{n-1}$: $1$ exactly when $\sigma$ satisfies some literal of $C$, with the
variables $x_i$, $i \ge n$, read as $0$ (`extend`). -/
noncomputable def clauseValue {n : ℕ} (C : CNFClause) (σ : Fin n → Bool) : Bool :=
  decide (CNFClause.Satisfies (extend σ) C)

/-- **Variables of a CNF formula below a bound.** Every literal of every clause of $\varphi$ has a
variable $x_i$ with $i < n$: $\varphi$ is a formula on the variables $x_0, \dots, x_{n-1}$. -/
def VarsBelow (φ : CNF) (n : ℕ) : Prop :=
  ∀ C ∈ φ, ∀ l ∈ C, l.1 < n

/-- **Inference rule of an OBDD proof.** How a line of a proof with $t$ lines is obtained: as an
axiom representing a clause of the formula, by join from lines $k$ and $\ell$, or by weakening or
reordering from line $j$. -/
inductive Rule (t : ℕ) where
  /-- The line represents a clause of the formula. -/
  | clause
  /-- The line represents the conjunction of lines `k` and `l`. -/
  | join (k l : Fin t)
  /-- The line is semantically implied by line `j`. -/
  | weakening (j : Fin t)
  /-- The line is equivalent to line `j`, in its own order. -/
  | reordering (j : Fin t)

/-- **Premise uses of a line.** How many times a rule uses line $j$ as a premise: a join of lines
$k$ and $\ell$ uses each of them once, so twice when $k = \ell = j$. -/
def Rule.uses {t : ℕ} : Rule t → Fin t → ℕ
  | .clause, _ => 0
  | .join k l, j => (if k = j then 1 else 0) + (if l = j then 1 else 0)
  | .weakening j', j => if j' = j then 1 else 0
  | .reordering j', j => if j' = j then 1 else 0

/-- **Rules of an OBDD proof system.** Which rules besides join a system allows: weakening, and
reordering. -/
structure Rules where
  /-- Whether the weakening rule is allowed. -/
  weakening : Bool
  /-- Whether the reordering rule is allowed. -/
  reordering : Bool

namespace Rules

/-- **The system $\mathrm{OBDD}(\wedge)$.** It allows only join.

Source: S. Buss, D. Itsykson, A. Knop and D. Sokolov, *Reordering Rule Makes OBDD Proof Systems
Stronger*, CCC 2018, Section 2.2.3. -/
def join : Rules := ⟨false, false⟩

/-- **The system $\mathrm{OBDD}(\wedge, \mathrm{weakening})$.** It allows join and weakening.

Source: S. Buss, D. Itsykson, A. Knop and D. Sokolov, *Reordering Rule Makes OBDD Proof Systems
Stronger*, CCC 2018, Section 2.2.3. -/
def joinWeakening : Rules := ⟨true, false⟩

/-- **The system $\mathrm{OBDD}(\wedge, \mathrm{reordering})$.** It allows join and reordering.

Source: S. Buss, D. Itsykson, A. Knop and D. Sokolov, *Reordering Rule Makes OBDD Proof Systems
Stronger*, CCC 2018, Section 2.2.3. -/
def joinReordering : Rules := ⟨false, true⟩

/-- **The system $\mathrm{OBDD}(\wedge, \mathrm{weakening}, \mathrm{reordering})$.** It allows
join, weakening and reordering.

Source: S. Buss, D. Itsykson, A. Knop and D. Sokolov, *Reordering Rule Makes OBDD Proof Systems
Stronger*, CCC 2018, Section 2.2.3. -/
def joinWeakeningReordering : Rules := ⟨true, true⟩

end Rules

/-- **Candidate OBDD proof.** A sequence of $t$ lines $D_1, \dots, D_t$ on the variables
$x_0, \dots, x_{n-1}$: each line $i$ has an order $\pi_i$, a binary decision diagram $D_i$ and the
rule that justifies it. `IsRefutation` says when it is an OBDD proof of a formula. -/
structure Proof (n : ℕ) where
  /-- The number of lines. -/
  length : ℕ
  /-- The order of each line. -/
  order : Fin length → Equiv.Perm (Fin n)
  /-- The diagram of each line. -/
  diagram : Fin length → GraphBDD n
  /-- The rule that justifies each line. -/
  rule : Fin length → Rule length

namespace Proof

variable {n : ℕ} (P : Proof n)

/-- **A correctly justified line.** Line $i$ of $P$ is a $\pi_i$-OBDD and, according to its rule:
* it represents a clause of $\varphi$;
* or it represents $D_k \wedge D_\ell$ for lines $k, \ell < i$ with $\pi_i = \pi_k = \pi_\ell$
  (join);
* or the rules $R$ allow weakening, and $D_j$ semantically implies $D_i$ (every assignment that
  satisfies $D_j$ satisfies $D_i$) for a line $j < i$ with $\pi_i = \pi_j$;
* or the rules $R$ allow reordering, and $D_i$ is equivalent to $D_j$ (represents the same
  function) for a line $j < i$.

Source: S. Buss, D. Itsykson, A. Knop and D. Sokolov, *Reordering Rule Makes OBDD Proof Systems
Stronger*, CCC 2018, Section 2.2.3. -/
def LineValid (R : Rules) (φ : CNF) (i : Fin P.length) : Prop :=
  (P.diagram i).IsOrdered (P.order i) ∧
    match P.rule i with
    | .clause => ∃ C ∈ φ, ∀ σ, (P.diagram i).value σ = clauseValue C σ
    | .join k l => k < i ∧ l < i ∧ P.order k = P.order i ∧ P.order l = P.order i ∧
        ∀ σ, (P.diagram i).value σ = ((P.diagram k).value σ && (P.diagram l).value σ)
    | .weakening j => R.weakening = true ∧ j < i ∧ P.order j = P.order i ∧
        ∀ σ, (P.diagram j).value σ = true → (P.diagram i).value σ = true
    | .reordering j => R.reordering = true ∧ j < i ∧
        ∀ σ, (P.diagram i).value σ = (P.diagram j).value σ

/-- **OBDD proof.** For rules $R$ (the system $\mathrm{OBDD}(\wedge)$ with the weakening and
reordering rules that $R$ allows) and a CNF formula $\varphi$, $P$ is an OBDD proof of $\varphi$
(a refutation) when $\varphi$ is a formula on the variables $x_0, \dots, x_{n-1}$ of the lines
(`VarsBelow`), $P$ has at least one line, every line is correctly justified (`LineValid`), and the
last line $D_t$ represents the constant false function.

Source: S. Buss, D. Itsykson, A. Knop and D. Sokolov, *Reordering Rule Makes OBDD Proof Systems
Stronger*, CCC 2018, Section 2.2.3. -/
def IsRefutation (R : Rules) (φ : CNF) : Prop :=
  VarsBelow φ n ∧ (∀ i, P.LineValid R φ i) ∧
    ∃ h : 0 < P.length, ∀ σ, (P.diagram ⟨P.length - 1, by omega⟩).value σ = false

/-- **Size of an OBDD proof.** The sum $\sum_{i=1}^{t} |D_i|$ of the numbers of vertices of its
lines.

Source: S. Buss, D. Itsykson, A. Knop and D. Sokolov, *Reordering Rule Makes OBDD Proof Systems
Stronger*, CCC 2018, Section 2.2.3. -/
def size : ℕ :=
  ∑ i, (P.diagram i).size

/-- **Tree-like OBDD proof.** Every line is used as a premise of an inference at most once, a join
of a line with itself counting as two uses (`Rule.uses`).

Source: S. Buss, D. Itsykson, A. Knop and D. Sokolov, *Reordering Rule Makes OBDD Proof Systems
Stronger*, CCC 2018, Section 2.2.3. -/
def IsTreeLike : Prop :=
  ∀ j, ∑ i, (P.rule i).uses j ≤ 1

/-- **OBDD proof in one order.** All lines of $P$ have the order $\pi$; a
$\pi$-$\mathrm{OBDD}(\wedge)$ or $\pi$-$\mathrm{OBDD}(\wedge, \mathrm{weakening})$ proof is an
OBDD proof in that system all of whose lines have the order $\pi$.

Source: S. Buss, D. Itsykson, A. Knop and D. Sokolov, *Reordering Rule Makes OBDD Proof Systems
Stronger*, CCC 2018, Section 2.2.3. -/
def HasOrder (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i, P.order i = π

/-- **OBDD proofs are sound.** If a CNF formula $\varphi$ has an OBDD proof, with any rules, then
$\varphi$ is unsatisfiable. -/
theorem IsRefutation.not_cnfSat {R : Rules} {φ : CNF} {P : Proof n} (h : P.IsRefutation R φ) :
    ¬ CNFSat φ := by
  classical
  obtain ⟨hvars, hvalid, hpos, hlast⟩ := h
  rintro ⟨v, hv⟩
  let σ : Fin n → Bool := fun x => v x.val
  have key : ∀ m (i : Fin P.length), i.val = m → (P.diagram i).value σ = true := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i hi
      have ih' : ∀ j : Fin P.length, j < i → (P.diagram j).value σ = true :=
        fun j hj => ih j.val (hi ▸ hj) j rfl
      obtain ⟨-, hrule⟩ := hvalid i
      cases hr : P.rule i with
      | clause =>
        rw [hr] at hrule
        obtain ⟨C, hC, hval⟩ := hrule
        rw [hval, clauseValue, decide_eq_true_iff]
        obtain ⟨x, b, hxb, hvx⟩ := hv C hC
        have hx : x < n := hvars C hC (x, b) hxb
        exact ⟨(x, b), hxb, by simp [CNFLiteral.Satisfies, extend, hx, σ, hvx]⟩
      | join k l =>
        rw [hr] at hrule
        obtain ⟨hk, hl, -, -, hval⟩ := hrule
        rw [hval, ih' k hk, ih' l hl]
        rfl
      | weakening j =>
        rw [hr] at hrule
        obtain ⟨-, hj, -, hval⟩ := hrule
        exact hval σ (ih' j hj)
      | reordering j =>
        rw [hr] at hrule
        obtain ⟨-, hj, hval⟩ := hrule
        rw [hval, ih' j hj]
  have := key _ ⟨P.length - 1, by omega⟩ rfl
  rw [hlast σ] at this
  exact Bool.false_ne_true this

end Proof

end Cslib.Logic.LegacyPL.OBDDProof
