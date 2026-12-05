/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFormula
public import Cslib.Computability.Automata.Acceptors.Acceptor
public import Mathlib.Computability.NFA
public import Mathlib.Data.Fintype.Option

/-!
# Alternating automata on finite words

A transition is a positive Boolean formula in the next states. A run chooses actual children
whose labels satisfy that formula. Only nodes that exhaust the input must be final: if the empty
set of labels satisfies a transition, the branch may stop early.

`AlternatingFinite.finiteWordModel` packages the tree language, its backward characterization,
and the embedding of nondeterministic automata.

## References

* M. Y. Vardi, *An Automata-Theoretic Approach to Linear Temporal Logic*,
  [§2.5 and Proposition 15](https://www.cs.rice.edu/~vardi/papers/banff94rj.pdf).
-/

@[expose] public section

namespace Cslib.Automata

/-- Positive Boolean formulas with variables named by states. There is no negation constructor. -/
inductive PositiveFormula (Q : Type*)
  | var (q : Q)
  | const (b : Bool)
  | and (left right : PositiveFormula Q)
  | or (left right : PositiveFormula Q)

namespace PositiveFormula

variable {Q : Type*}

/-- Evaluate variables by membership in the set of child labels. -/
def Satisfies : PositiveFormula Q → Set Q → Prop
  | .var q, s => q ∈ s
  | .const b, _ => b = true
  | .and f g, s => f.Satisfies s ∧ g.Satisfies s
  | .or f g, s => f.Satisfies s ∨ g.Satisfies s

/-- Adding child labels preserves satisfaction. -/
theorem mono (f : PositiveFormula Q) {s t : Set Q} (h : s ⊆ t) : f.Satisfies s → f.Satisfies t := by
  induction f with
  | var q => exact fun hq => h hq
  | const => exact id
  | and _ _ ih₁ ih₂ => exact And.imp ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact Or.imp ih₁ ih₂

/-- Interpret the positive fragment in ordinary Boolean formulas, numbering the state variables
by `index`. No translation of ordinary negation in the opposite direction is required. -/
def toBooleanFormula {n : ℕ} (index : Q → Fin n) : PositiveFormula Q → Complexity.BooleanFormula n
  | .var q => .input (index q)
  | .const b => .const b
  | .and f g => .and (f.toBooleanFormula index) (g.toBooleanFormula index)
  | .or f g => .or (f.toBooleanFormula index) (g.toBooleanFormula index)

/-- The ordinary Boolean interpreter agrees with satisfaction on the induced set of states. -/
theorem eval_toBooleanFormula {n : ℕ} (index : Q → Fin n) (v : Fin n → Bool)
    (f : PositiveFormula Q) :
    (f.toBooleanFormula index).eval v = true ↔ f.Satisfies {q | v (index q) = true} := by
  induction f <;> simp [toBooleanFormula, Complexity.BooleanFormula.eval, Satisfies, *]

/-- A disjunction of named successors. The empty disjunction is false. -/
def anyOf {ι : Type*} (label : ι → Q) : List ι → PositiveFormula Q
  | [] => .const false
  | x :: xs => .or (.var (label x)) (anyOf label xs)

/-- A disjunction requires at least one listed successor to be present. -/
theorem satisfies_anyOf {ι : Type*} (label : ι → Q) (xs : List ι) (s : Set Q) :
    (anyOf label xs).Satisfies s ↔ ∃ x ∈ xs, label x ∈ s := by
  induction xs with
  | nil => simp [anyOf, Satisfies]
  | cons x xs ih => simp [anyOf, Satisfies, ih]

end PositiveFormula

/-- A finite-word alternating automaton on a finite nonempty alphabet. The distinguished initial
state witnesses that the finite state type is nonempty. -/
structure AlternatingFinite (Q α : Type*) [Fintype Q] [Fintype α] [Nonempty α] where
  /-- Label of the root. -/
  start : Q
  /-- States allowed at the end of the input. -/
  final : Set Q
  /-- Positive obligations on the set of successor labels. -/
  step : Q → α → PositiveFormula Q

namespace AlternatingFinite

universe u v

variable {Q : Type u} {α : Type v} [Fintype Q] [Fintype α] [Nonempty α] (A : AlternatingFinite Q α)

/-- A finite state-labelled run on a residual word. At a branch `label i` is the root of the
`i`th child. Labels need not be distinct; the transition sees their set, not their multiplicity.
Running out of input ends a run, whether or not that leaf is accepting. -/
inductive Run : Q → List α → Type (max u v)
  | leaf (q : Q) : Run q []
  | branch {q : Q} {a : α} {w : List α} (k : ℕ) (bound : k ≤ Fintype.card Q)
      (label : Fin k → Q) (valid : (A.step q a).Satisfies (Set.range label))
      (child : (i : Fin k) → Run (label i) w) : Run q (a :: w)

variable {A} {q : Q} {w : List α}

/-- Number of children at the root, counting repeated labels separately. -/
def Run.arity : {q : Q} → {w : List α} → A.Run q w → ℕ
  | _, _, .leaf _ => 0
  | _, _, .branch k _ _ _ _ => k

/-- Every subtree has at most as many children as the automaton has states. -/
theorem Run.arity_le (r : A.Run q w) : r.arity ≤ Fintype.card Q := by
  cases r with
  | leaf => exact Nat.zero_le _
  | branch _ bound _ _ _ => exact bound

/-- The maximal distance from the root to a node. A branch with no children has depth zero. -/
def Run.depth : {q : Q} → {w : List α} → A.Run q w → ℕ
  | _, _, .leaf _ => 0
  | _, _, .branch _ _ _ _ child => Finset.univ.sup fun i => (child i).depth + 1

/-- Every edge consumes one symbol, including when some branches stop before the input ends. -/
theorem Run.depth_le (r : A.Run q w) : r.depth ≤ w.length := by
  induction r with
  | leaf => exact Nat.le_refl 0
  | branch k bound label valid child ih =>
    exact Finset.sup_le fun i _ => Nat.succ_le_succ (ih i)

/-- All nodes that have exhausted the input are final. A childless internal node has no such
obligation, but its transition still had to be satisfied by the empty set of child labels. -/
def Run.Accepting : {q : Q} → {w : List α} → A.Run q w → Prop
  | _, _, .leaf s => s ∈ A.final
  | _, _, .branch _ _ _ _ child => ∀ i, (child i).Accepting

/-- Set of labels occurring exactly `d` edges below the root. -/
def Run.labelsAt : {q : Q} → {w : List α} → A.Run q w → ℕ → Set Q
  | q, _, _, 0 => {q}
  | _, _, .leaf _, _ + 1 => ∅
  | _, _, .branch _ _ _ _ child, d + 1 => ⋃ i, (child i).labelsAt d

/-- Acceptance imposes finality precisely at the level equal to the input length. A shorter
branch makes no contribution to that level. -/
theorem Run.accepting_iff (r : A.Run q w) : r.Accepting ↔ r.labelsAt w.length ⊆ A.final := by
  induction r with
  | leaf => simp [Run.Accepting, Run.labelsAt]
  | branch _ _ _ _ _ ih => simp [Run.Accepting, Run.labelsAt, Set.iUnion_subset_iff, ih]

variable (A)

/-- The alternating language: words admitting a run rooted at the initial state with every
end-of-input leaf final. -/
def language : Language α := {w | ∃ r : A.Run A.start w, r.Accepting}

instance : Acceptor (AlternatingFinite Q α) α where
  Accepts A w := w ∈ A.language

/-- Work backwards from the final states, evaluating each transition on the good suffix states. -/
def backward : List α → Set Q
  | [] => A.final
  | a :: w => {q | (A.step q a).Satisfies (backward w)}

/-- A run with accepting children can only choose states good for the remaining word. Conversely,
choosing all good states gives finitely many children, each with its own accepting run. -/
theorem exists_accepting_iff (q : Q) (w : List α) :
    (∃ r : A.Run q w, r.Accepting) ↔ q ∈ A.backward w := by
  classical
  induction w generalizing q with
  | nil =>
    constructor
    · rintro ⟨r, hr⟩
      cases r
      exact hr
    · exact fun h => ⟨.leaf q, h⟩
  | cons a w ih =>
    constructor
    · rintro ⟨r, hr⟩
      cases r with
      | branch k bound label valid child =>
        apply (A.step q a).mono _ valid
        rintro _ ⟨i, rfl⟩
        exact (ih _).mp ⟨child i, hr i⟩
    · intro h
      let s := (A.backward w).toFinset
      let e := s.equivFin
      let label (i : Fin s.card) : Q := e.symm i
      have good (i : Fin s.card) : label i ∈ A.backward w :=
        Set.mem_toFinset.mp (e.symm i).property
      have cover : A.backward w ⊆ Set.range label := by
        intro t ht
        exact ⟨e ⟨t, Set.mem_toFinset.mpr ht⟩, by simp [label]⟩
      choose child accept using fun i => (ih (label i)).mpr (good i)
      exact ⟨.branch s.card s.card_le_univ label ((A.step q a).mono cover h) child, accept⟩

/-- An accepting run of depth zero on a nonempty word exists exactly when the empty successor
set satisfies the first transition. This tests the formula's meaning, not its outermost symbol. -/
theorem stop_iff (q : Q) (a : α) (w : List α) :
    (∃ r : A.Run q (a :: w), r.depth = 0 ∧ r.Accepting) ↔ (A.step q a).Satisfies ∅ := by
  constructor
  · rintro ⟨r, hz, _⟩
    cases r with
    | branch k bound label valid child =>
      apply (A.step q a).mono _ valid
      rintro _ ⟨i, rfl⟩
      have h : (child i).depth + 1 ≤ (Finset.univ.sup fun j => (child j).depth + 1) :=
        Finset.le_sup (f := fun j => (child j).depth + 1) (Finset.mem_univ i)
      change (Finset.univ.sup fun j => (child j).depth + 1) = 0 at hz
      omega
  · intro h
    refine ⟨.branch 0 (Nat.zero_le _) Fin.elim0 ?_ (fun i => i.elim0), ?_, ?_⟩
    · exact (A.step q a).mono (Set.empty_subset _) h
    · simp [Run.depth]
    · exact fun (i : Fin 0) => i.elim0

/-- Membership at the initial state may be checked without constructing a tree. -/
theorem mem_language_iff (w : List α) : w ∈ A.language ↔ A.start ∈ A.backward w :=
  A.exists_accepting_iff A.start w

section Nondeterministic

variable {R : Type*}

/-- Expand an NFA set of successors into a finite disjunction. -/
noncomputable def disjoin (label : Q → R) (s : Set Q) : PositiveFormula R := by
  classical
  exact .anyOf label s.toFinset.toList

private theorem satisfies_disjoin (label : Q → R) (s : Set Q) (t : Set R) :
    (disjoin label s).Satisfies t ↔ ∃ q ∈ s, label q ∈ t := by
  classical
  simp [disjoin, PositiveFormula.satisfies_anyOf]

variable [Fintype R]

/-- A state `r` represents `origins r` at the next letter; each successor `q` of that set
is labelled `label q`. When `origins (label q) = {q}`, subsequent steps are the usual
single-state NFA steps. -/
noncomputable def fromStarts (N : NFA α Q) (root : R) (origins : R → Set Q)
    (label : Q → R) : AlternatingFinite R α where
  start := root
  final := {r | ∃ q ∈ origins r, q ∈ N.accept}
  step r a := disjoin label (N.stepSet (origins r) a)

private theorem backward_fromStarts (N : NFA α Q) (root : R) (origins : R → Set Q)
    (label : Q → R) (single : ∀ q, origins (label q) = {q}) (r : R) (w : List α) :
    r ∈ (fromStarts N root origins label).backward w ↔ w ∈ N.acceptsFrom (origins r) := by
  induction w generalizing r with
  | nil => exact (N.nil_mem_acceptsFrom).symm
  | cons a w ih =>
    change (disjoin label (N.stepSet (origins r) a)).Satisfies _ ↔ _
    rw [satisfies_disjoin, N.cons_mem_acceptsFrom]
    simp only [ih, single, NFA.mem_acceptsFrom]
    constructor
    · rintro ⟨q, hq, t, ht, h⟩
      exact ⟨t, ht, NFA.mem_evalFrom_iff_exists.mpr ⟨q, hq, h⟩⟩
    · rintro ⟨t, ht, h⟩
      obtain ⟨q, hq, h⟩ := NFA.mem_evalFrom_iff_exists.mp h
      exact ⟨q, hq, t, ht, h⟩

/-- Use the NFA's disjunctive transitions on its own states, with `q` as the sole start. -/
noncomputable def ofNFAFrom (N : NFA α Q) (q : Q) : AlternatingFinite Q α :=
  fromStarts N q (fun t => {t}) id

/-- A single initial state needs no new state. -/
theorem language_ofNFAFrom (N : NFA α Q) (q : Q) :
    (ofNFAFrom N q).language = N.acceptsFrom {q} := by
  ext w
  exact ((ofNFAFrom N q).mem_language_iff w).trans
    (backward_fromStarts N q (fun t => {t}) id (fun _ => rfl) q w)

/-- Embed any finite NFA using a fresh root `none`. It represents the entire initial set, even
when that set is empty. Its finality records whether the NFA accepts the empty word. -/
noncomputable def ofNFA (N : NFA α Q) : AlternatingFinite (Option Q) α :=
  fromStarts N none (fun r => r.elim N.start fun q => {q}) some

/-- The fresh initial state is final precisely when an original start is final. -/
theorem ofNFA_start_final (N : NFA α Q) :
    (ofNFA N).start ∈ (ofNFA N).final ↔ ∃ q ∈ N.start, q ∈ N.accept := Iff.rfl

/-- The fresh-root construction preserves the NFA language on all finite words. -/
theorem language_ofNFA (N : NFA α Q) : (ofNFA N).language = N.accepts := by
  rw [NFA.accepts_eq_acceptsFrom_start]
  ext w
  exact ((ofNFA N).mem_language_iff w).trans
    (backward_fromStarts N none (fun r => r.elim N.start fun q => {q}) some (fun _ => rfl) none w)

end Nondeterministic

/-- The finite-word semantics for a fixed state space and alphabet. `finiteWordModel` supplies
this entire interface, including its run-tree and nondeterministic laws, from the carriers alone.
The NFA clauses do not require a chosen initial state in the NFA's original state space. -/
structure FiniteWordModel (Q α : Type*) [Fintype Q] [Fintype α] [Nonempty α] where
  /-- Assign a language to each alternating machine. -/
  words : AlternatingFinite Q α → Language α
  /-- Membership is witnessed by an accepting tree with the specified root. -/
  witness (A : AlternatingFinite Q α) (w : List α) :
    w ∈ words A ↔ ∃ r : A.Run A.start w, r.Accepting
  /-- The cardinality and input-length bounds hold for every run, not just accepting ones. -/
  bounds {A : AlternatingFinite Q α} {q w} (r : A.Run q w) :
    r.arity ≤ Fintype.card Q ∧ r.depth ≤ w.length
  /-- The accepting labels are tested at the terminal level, not at shorter leaves. -/
  terminal {A : AlternatingFinite Q α} {q w} (r : A.Run q w) :
    r.Accepting ↔ r.labelsAt w.length ⊆ A.final
  /-- Positive transitions permit arbitrary enlargements of a satisfying successor set. -/
  monotone (f : PositiveFormula Q) {s t : Set Q} : s ⊆ t → f.Satisfies s → f.Satisfies t
  /-- The one-node run on a nonempty suffix exists exactly for empty-set satisfaction. -/
  stop (A : AlternatingFinite Q α) (q : Q) (a : α) (w : List α) :
    (∃ r : A.Run q (a :: w), r.depth = 0 ∧ r.Accepting) ↔ (A.step q a).Satisfies ∅
  /-- Backward evaluation recognizes exactly the states with accepting run trees. -/
  evaluate (A : AlternatingFinite Q α) (q : Q) (w : List α) :
    (∃ r : A.Run q w, r.Accepting) ↔ q ∈ A.backward w
  /-- Empty input tests the initial state itself. -/
  emptyWord (A : AlternatingFinite Q α) : [] ∈ words A ↔ A.start ∈ A.final
  /-- A specified NFA initial state can be used directly, without changing the state space. -/
  singletonStart (N : NFA α Q) (q : Q) : words (ofNFAFrom N q) = N.acceptsFrom {q}
  /-- The fresh-root language agrees with the NFA for every word and every start set. -/
  nfa (N : NFA α Q) : (ofNFA N).language = N.accepts
  /-- The fresh root accounts for empty-word acceptance even with multiple starts. -/
  rootFinal (N : NFA α Q) : (ofNFA N).start ∈ (ofNFA N).final ↔ ∃ q ∈ N.start, q ∈ N.accept

/-- Construct the language semantics of all finite-word alternating automata on `Q` over `α`:
positive transitions are tested on the labels of actual bounded run trees, backward evaluation is
equivalent, and disjunctive transitions preserve nondeterministic languages, including at ε. -/
def finiteWordModel (Q α : Type*) [Fintype Q] [Fintype α] [Nonempty α] : FiniteWordModel Q α where
  words := language
  witness _ _ := Iff.rfl
  bounds r := ⟨r.arity_le, r.depth_le⟩
  terminal r := r.accepting_iff
  monotone f := f.mono
  stop := stop_iff
  evaluate := exists_accepting_iff
  emptyWord A := A.mem_language_iff []
  singletonStart := language_ofNFAFrom
  nfa := language_ofNFA
  rootFinal := ofNFA_start_final

end AlternatingFinite

end Cslib.Automata
