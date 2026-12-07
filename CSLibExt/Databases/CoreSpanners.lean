/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.RegularExpressions
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Basic

/-!
# Core document spanners

A spanner assigns to each word a relation of tuples of *positions*, not substrings.
The terminal type `α` and the type `X` of variable names have separate roles. The usual
setting is a finite alphabet of at least two letters and an infinite supply of names; the
semantics below works without those cardinality assumptions. Only each tuple's schema is finite.

Dominik D. Freydenberger and Mario Holldack, *Document Spanners: From Expressive Power to
Decision Problems*, Theory of Computing Systems 62 (2018), 854–898,
<https://doi.org/10.1007/s00224-017-9770-0>, §§2.1–2.2, Definitions 2.6–2.15, and §4.2.

Document spanners, the parse trees of regex formulas, and regular and core spanners are due to
R. Fagin, B. Kimelfeld, F. Reiss and S. Vansummeren, *Document Spanners: A Formal Approach to
Information Extraction*, J. ACM 62(2) (2015), Article 12, <https://doi.org/10.1145/2699442>.
-/

@[expose] public section

namespace Cslib.Databases.DocumentSpanner

variable {α X : Type*}

/-- Half-open interval of boundary positions in a word of length `n`. Subtracting one from both of
Freydenberger and Holldack's endpoints gives this zero-based convention, including the final
boundary. -/
abbrev Span (n : ℕ) := {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2}

/-- The entire word as a span, including the empty word. -/
def Span.whole (n : ℕ) : Span n := ⟨(0, Fin.last n), Fin.zero_le _⟩

/-- The word covered by a span; different spans can have the same contents. -/
def Span.text (w : List α) (s : Span w.length) : List α :=
  (w.drop s.val.1.val).take (s.val.2.val - s.val.1.val)

/-- A spanner of schema `V` has one column of spans for each name in `V`. Its output relation
is finite since both the schema and the set of spans of a fixed word are finite. -/
abbrev Spanner (α X : Type*) (V : Finset X) := (w : List α) → Set (V → Span w.length)

/-- Capture-free subexpressions use Mathlib regexes, including all stars. The remaining
constructors are the operations that may enclose captures. This syntax therefore excludes
references and binding inside a star.

Source: D. D. Freydenberger and M. Holldack, *Document Spanners: From Expressive Power to Decision
Problems*, Theory Comput. Syst. 62 (2018), 854–898, Definition 2.8. -/
inductive Formula (α X : Type*) where
  | plain (r : RegularExpression α)
  | alt (left right : Formula α X)
  | seq (left right : Formula α X)
  | bind (name : X) (body : Formula α X)

variable [DecidableEq X]

/-- Names occurring in the syntax, including branches with no successful parse. -/
def Formula.vars : Formula α X → Finset X
  | .plain _ => ∅
  | .alt p q | .seq p q => p.vars ∪ q.vars
  | .bind x p => insert x p.vars

/-- A binding of `x` must not enclose another binding of `x`.

Source: D. D. Freydenberger and M. Holldack, *Document Spanners: From Expressive Power to Decision
Problems*, Theory Comput. Syst. 62 (2018), 854–898, Definition 2.1. -/
def Formula.WellFormed : Formula α X → Prop
  | .plain _ => True
  | .alt p q | .seq p q => p.WellFormed ∧ q.WellFormed
  | .bind x p => x ∉ p.vars ∧ p.WellFormed

/-- The capture list of a successful parse of the slice `s` of `w`. Capture-free parse trees
with the same word are indistinguishable here: none contributes a binding. At a concatenation
the two spans partition the original interval; thus the locations in the list are absolute. -/
def Formula.Parses (w : List α) : Formula α X → Span w.length → List (X × Span w.length) → Prop
  | .plain r, s, cs => cs = [] ∧ s.text w ∈ r.matches'
  | .alt p q, s, cs => p.Parses w s cs ∨ q.Parses w s cs
  | .seq p q, s, cs => ∃ (a b : Span w.length) (l r : List (X × Span w.length)),
      a.val.1 = s.val.1 ∧ a.val.2 = b.val.1 ∧ b.val.2 = s.val.2 ∧
      p.Parses w a l ∧ q.Parses w b r ∧ cs = l ++ r
  | .bind x p, s, cs => ∃ rest, p.Parses w s rest ∧ cs = (x, s) :: rest

/-- Exactly one binding *occurrence* for every variable in every successful whole-word parse.
Counting names in the list distinguishes two bindings even when their spans coincide. -/
def Formula.Functional (p : Formula α X) : Prop :=
  ∀ (w : List α) (cs : List (X × Span w.length)), p.Parses w (.whole w.length) cs →
    ∀ x ∈ p.vars, (cs.map Prod.fst).count x = 1

/-- A well-formed functional regex formula (RGX).

Source: D. D. Freydenberger and M. Holldack, *Document Spanners: From Expressive Power to Decision
Problems*, Theory Comput. Syst. 62 (2018), 854–898, Definitions 2.8–2.9. -/
structure RGX (α X : Type*) [DecidableEq X] where
  /-- Underlying capture formula. -/
  formula : Formula α X
  /-- No nested rebinding of a name. -/
  wellFormed : formula.WellFormed
  /-- Every successful parse binds each syntactic variable once. -/
  functional : formula.Functional

/-- All tuples extracted by successful parses, not just one preferred parse.

Source: D. D. Freydenberger and M. Holldack, *Document Spanners: From Expressive Power to Decision
Problems*, Theory Comput. Syst. 62 (2018), 854–898, Definition 2.11. -/
def RGX.denote (r : RGX α X) : Spanner α X r.formula.vars := fun w =>
  {t | ∃ cs, r.formula.Parses w (.whole w.length) cs ∧ ∀ x : r.formula.vars, (x.val, t x) ∈ cs}

/-- Finite spanner representations. The flag controls the operator alphabet: `false` permits
union, projection and natural join (regular); `true` additionally permits string selection
(core). A schema index enforces union compatibility and the projection and selection domains. -/
inductive Representation (α X : Type*) [DecidableEq X] (withSelection : Bool) : Finset X → Type _
  | atom (r : RGX α X) : Representation α X withSelection r.formula.vars
  | union {V} (p q : Representation α X withSelection V) : Representation α X withSelection V
  | project {U V} (h : U ⊆ V) (p : Representation α X withSelection V) :
      Representation α X withSelection U
  | join {U V} (p : Representation α X withSelection U) (q : Representation α X withSelection V) :
      Representation α X withSelection (U ∪ V)
  | select {V : Finset X} (enabled : withSelection = true) (names : List (↥V))
      (p : Representation α X withSelection V) : Representation α X withSelection V

/-- Interpret the representation on each document. Join compares *positions* on common columns,
whereas a selection compares the *contents* of its named spans.

Source: D. D. Freydenberger and M. Holldack, *Document Spanners: From Expressive Power to Decision
Problems*, Theory Comput. Syst. 62 (2018), 854–898, Definition 2.13. -/
def Representation.denote {b : Bool} {V : Finset X} : Representation α X b V → Spanner α X V
  | .atom r => r.denote
  | .union p q => fun w => p.denote w ∪ q.denote w
  | .project h p => fun w => (fun t x => t ⟨x.val, h x.property⟩) '' p.denote w
  | .join p q => fun w => {t |
      (fun x => t ⟨x.val, Finset.mem_union_left _ x.property⟩) ∈ p.denote w ∧
      (fun x => t ⟨x.val, Finset.mem_union_right _ x.property⟩) ∈ q.denote w}
  | .select _ names p => fun w => {t ∈ p.denote w |
      ∀ x ∈ names, ∀ y ∈ names, (t x).text w = (t y).text w}

/-- The semantic class of core spanners. Membership means denotability, not that an
arbitrary word-to-relation function is itself an expression.

Source: D. D. Freydenberger and M. Holldack, *Document Spanners: From Expressive Power to Decision
Problems*, Theory Comput. Syst. 62 (2018), 854–898, Definition 2.15, pp. 862–863. -/
def IsCoreSpanner {V : Finset X} (P : Spanner α X V) : Prop :=
  ∃ r : Representation α X true V, r.denote = P

omit [DecidableEq X] in
/-- Every answer relation is finite, even for an infinite ambient set of names or words. -/
theorem finite_output {V : Finset X} (P : Spanner α X V) (w : List α) : (P w).Finite := by
  classical
  let _ : Fintype (Span w.length) := Subtype.fintype _
  exact Set.toFinite _

omit [DecidableEq X] in
/-- A capture-free regex has exactly its ordinary language semantics at the whole-word span. -/
theorem Formula.parses_plain_whole (r : RegularExpression α) (w : List α)
    (cs : List (X × Span w.length)) :
    (plain r : Formula α X).Parses w (.whole w.length) cs ↔ cs = [] ∧ w ∈ r.matches' := by
  simp [Parses, Span.text, Span.whole]

/-- Regard a finite-schema tuple as an ambient named database tuple. This allows extensional
comparison even between two representations whose syntactic schemas differ. -/
def namedTuple {D : Type*} {V : Finset X} (t : V → D) : X → Option D :=
  fun x => if hx : x ∈ V then some (t ⟨x, hx⟩) else none

/-- Outputs compared as sets of named tuples, forgetting no column name or span. -/
def Spanner.namedRows {V : Finset X} (P : Spanner α X V) (w : List α) :
    Set (X → Option (Span w.length)) :=
  namedTuple '' P w

/-- The universal spanner returns every tuple on its schema, including the unique empty tuple
when there are no columns.

Source: D. D. Freydenberger and M. Holldack, *Document Spanners: From Expressive Power to Decision
Problems*, Theory Comput. Syst. 62 (2018), 854–898, Definition 2.7. -/
def universal (α : Type*) (V : Finset X) : Spanner α X V := fun _ => Set.univ

namespace Representation

variable {U V : Finset X}

/-- Universality is equality to the all-tuples spanner on every word.

Source: D. D. Freydenberger and M. Holldack, *Document Spanners: From Expressive Power to Decision
Problems*, Theory Comput. Syst. 62 (2018), 854–898, §4.2, question 3. -/
def IsUniversal (p : Representation α X true V) : Prop := p.denote = universal α V

/-- Equivalence is equality of output relations on every word.

Source: D. D. Freydenberger and M. Holldack, *Document Spanners: From Expressive Power to Decision
Problems*, Theory Comput. Syst. 62 (2018), 854–898, §4.2, question 4. -/
def Equivalent (p : Representation α X true U) (q : Representation α X true V) : Prop :=
  ∀ w, p.denote.namedRows w = q.denote.namedRows w

/-- Containment is inclusion of output relations on every word.

Source: D. D. Freydenberger and M. Holldack, *Document Spanners: From Expressive Power to Decision
Problems*, Theory Comput. Syst. 62 (2018), 854–898, §4.2, question 5. -/
def ContainedIn (p : Representation α X true U) (q : Representation α X true V) : Prop :=
  ∀ w, p.denote.namedRows w ⊆ q.denote.namedRows w

/-- Regularity is *definability* by some representation without selections, not the absence
of a selection symbol in the given representation.

Source: D. D. Freydenberger and M. Holldack, *Document Spanners: From Expressive Power to Decision
Problems*, Theory Comput. Syst. 62 (2018), 854–898, §4.2, question 6. -/
def IsRegular (p : Representation α X true V) : Prop :=
  ∃ q : Representation α X false V, q.denote = p.denote

end Representation

end Cslib.Databases.DocumentSpanner
