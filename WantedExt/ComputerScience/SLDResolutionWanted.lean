/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Foundations.Unification.Basic
public import Mathlib.ModelTheory.Syntax

/-!
# SLD resolution

Standardized-apart SLD derivations of definite logic programs and the independence of
history-dependent selection rules.
-/

@[expose] public section

namespace Cslib.LogicProgramming.SLD

universe u v

/-- **First-order atoms for SLD resolution.** A predicate symbol applied to its arity-correct
sequence of first-order terms. -/
structure Atom (L : FirstOrder.Language.{u, v}) where
  arity : ℕ
  predicate : L.Relations arity
  args : Fin arity → L.Term ℕ

abbrev Query (L : FirstOrder.Language.{u, v}) := List (Atom L)

/-- **Definite clauses.** A definite clause, represented by its head and ordered body. -/
abbrev Clause (L : FirstOrder.Language.{u, v}) := Atom L × Query L

abbrev Substitution (L : FirstOrder.Language.{u, v}) := ℕ → L.Term ℕ

def Atom.subst {L : FirstOrder.Language.{u, v}} (a : Atom L) (θ : Substitution L) :
    Atom L := ⟨a.arity, a.predicate, fun i ↦ (a.args i).subst θ⟩

def Atom.relabel {L : FirstOrder.Language.{u, v}} (a : Atom L) (ρ : Equiv.Perm ℕ) :
    Atom L := ⟨a.arity, a.predicate, fun i ↦ (a.args i).relabel ρ⟩

def Atom.vars {L : FirstOrder.Language.{u, v}} (a : Atom L) : Finset ℕ :=
  Finset.univ.biUnion fun i ↦ (a.args i).varFinset

def queryVars {L : FirstOrder.Language.{u, v}} (q : Query L) : Finset ℕ :=
  q.foldr (fun a vs ↦ a.vars ∪ vs) ∅

def clauseVars {L : FirstOrder.Language.{u, v}} (c : Clause L) : Finset ℕ :=
  c.1.vars ∪ queryVars c.2

/-- **Variables of a substitution.** Domain and range variables of the nonidentity bindings of a
substitution. -/
def substitutionVars {L : FirstOrder.Language.{u, v}} (θ : Substitution L) : Set ℕ :=
  {x | θ x ≠ .var x} ∪ {y | ∃ x, θ x ≠ .var x ∧ y ∈ (θ x).varFinset}

/-- **Function and predicate symbols.** Function and predicate symbols are tagged separately and
retain their arities. -/
abbrev Symbol (L : FirstOrder.Language.{u, v}) :=
  (Σ n, L.Functions n) ⊕ (Σ n, L.Relations n)

/-- **Encoding terms for unification.** A variable stays a variable, and `f(t₁, …, tₙ)` becomes the
symbol `f` applied to the encodings of `t₁, …, tₙ` one argument at a time. -/
def encodeTerm {L : FirstOrder.Language.{u, v}} :
    L.Term ℕ → Unification.Term (Symbol L)
  | .var x => .var x
  | @FirstOrder.Language.Term.func _ _ n f args =>
      (List.ofFn fun i ↦ encodeTerm (args i)).foldl Unification.Term.node
        (.const (.inl ⟨n, f⟩))

def encodeAtom {L : FirstOrder.Language.{u, v}} (a : Atom L) :
    Unification.Term (Symbol L) :=
  (List.ofFn fun i ↦ encodeTerm (a.args i)).foldl Unification.Term.node
    (.const (.inr ⟨a.arity, a.predicate⟩))

/-- **Variants of program clauses.** A variant consistently renames all occurrences of every clause
variable. -/
def IsVariant {L : FirstOrder.Language.{u, v}} (P : Set (Clause L)) (input : Clause L) :
    Prop :=
  ∃ c ∈ P, ∃ ρ : Equiv.Perm ℕ,
    input = (c.1.relabel ρ, c.2.map fun a ↦ a.relabel ρ)

/-- **SLD steps.** A step records the query before it, the selected position in that query (so that
repeated occurrences of an atom are distinguished), the input clause, the substitution and the query
after it. -/
structure Step (L : FirstOrder.Language.{u, v}) where
  before : Query L
  selected : Fin before.length
  input : Clause L
  substitution : Substitution L
  after : Query L

/-- **The resolvent of an SLD step.** Replace the selected occurrence and then substitute throughout
the query. -/
def Step.resolvent {L : FirstOrder.Language.{u, v}} (s : Step L) : Query L :=
  (s.before.take s.selected.val ++ s.input.2 ++ s.before.drop (s.selected.val + 1)).map
    fun a ↦ a.subst s.substitution

/-- **Valid SLD steps.** An SLD step uses a fresh clause variant and any finite-support MGU, rather
than a particular unification algorithm. -/
def Step.Valid {L : FirstOrder.Language.{u, v}} (P : Set (Clause L)) (s : Step L) : Prop :=
  IsVariant P s.input ∧
    Disjoint (clauseVars s.input) (queryVars s.before) ∧
    ({x | s.substitution x ≠ .var x} : Set ℕ).Finite ∧
    Unification.IsMGU (fun x ↦ encodeTerm (s.substitution x))
      [(encodeAtom s.before[s.selected], encodeAtom s.input.1)] ∧
    s.after = s.resolvent

def terminal {L : FirstOrder.Language.{u, v}} (Q₀ : Query L) (d : List (Step L)) :
    Query L :=
  (d.getLast?.map Step.after).getD Q₀

/-- **Finite SLD derivations.** The derivations of `Q₀` from `P`, built step by step: each step
starts from the last query (`Q₀` at first) and is a valid SLD step. Its input clause is variable
disjoint from `Q₀` and from the input clauses and substitution variables of all earlier steps,
including variables no longer in the current query. -/
inductive Derivation {L : FirstOrder.Language.{u, v}} (P : Set (Clause L)) (Q₀ : Query L) :
    List (Step L) → Prop
  | nil : Derivation P Q₀ []
  | append {d : List (Step L)} (s : Step L)
      (history : Derivation P Q₀ d)
      (linked : s.before = terminal Q₀ d)
      (step : s.Valid P)
      (initialFresh : Disjoint (clauseVars s.input) (queryVars Q₀))
      (earlierFresh : ∀ t ∈ d,
        Disjoint (↑(clauseVars s.input) : Set ℕ)
          ((↑(clauseVars t.input) : Set ℕ) ∪ substitutionVars t.substitution)) :
      Derivation P Q₀ (d ++ [s])

/-- **Infinite SLD derivations.** A sequence of steps is an infinite SLD derivation of `Q₀` when
every finite prefix of it is an SLD derivation of `Q₀`. -/
def InfiniteDerivation {L : FirstOrder.Language.{u, v}} (P : Set (Clause L))
    (Q₀ : Query L) (d : ℕ → Step L) : Prop :=
  ∀ n, Derivation P Q₀ ((List.range n).map d)

def Successful {L : FirstOrder.Language.{u, v}} (P : Set (Clause L))
    (Q₀ : Query L) (d : List (Step L)) : Prop :=
  Derivation P Q₀ d ∧ terminal Q₀ d = []

/-- **Failed SLD derivations.** Failure at a selected occurrence means that no applicable fresh
input clause permits another SLD step at that occurrence. -/
def Failed {L : FirstOrder.Language.{u, v}} (P : Set (Clause L)) (Q₀ : Query L)
    (d : List (Step L)) (selected : Fin (terminal Q₀ d).length) : Prop :=
  Derivation P Q₀ d ∧
    ¬ ∃ s : Step L, s.selected.val = selected.val ∧ Derivation P Q₀ (d ++ [s])

/-- **The composed substitution of a derivation.** Chronological composition: first the first step's
substitution, then the second, etc. -/
def composedSubstitution {L : FirstOrder.Language.{u, v}} (d : List (Step L)) :
    Substitution L :=
  d.foldl (fun θ s ↦ fun x ↦ (θ x).subst s.substitution) FirstOrder.Language.Term.var

/-- **The computed answer substitution.** The composition restricted exactly to variables of the
initial query. -/
def computedAnswer {L : FirstOrder.Language.{u, v}} (Q₀ : Query L) (d : List (Step L)) :
    (↑(queryVars Q₀)) → L.Term ℕ :=
  fun x ↦ composedSubstitution d x.val

def computedInstance {L : FirstOrder.Language.{u, v}} (Q₀ : Query L) (d : List (Step L)) :
    Query L :=
  Q₀.map fun a ↦ a.subst (composedSubstitution d)

/-- **Selection rules.** A selection rule chooses, for every SLD derivation of `Q₀` from `P` whose
last query is nonempty, a position in that last query; it may depend on the whole derivation. -/
abbrev SelectionRule {L : FirstOrder.Language.{u, v}} (P : Set (Clause L)) (Q₀ : Query L) :=
  ∀ (d : List (Step L)), Derivation P Q₀ d →
    terminal Q₀ d ≠ [] → Fin (terminal Q₀ d).length

def Via {L : FirstOrder.Language.{u, v}} (P : Set (Clause L)) (Q₀ : Query L)
    (R : SelectionRule P Q₀) (d : List (Step L)) : Prop :=
  ∀ (i : Fin d.length) (hp : Derivation P Q₀ (d.take i.val))
    (hne : terminal Q₀ (d.take i.val) ≠ []),
    (R (d.take i.val) hp hne).val = d[i].selected.val

/-- **The leftmost selection rule.** Prolog's rule chooses the leftmost occurrence independently of
the preceding history. -/
def Leftmost {L : FirstOrder.Language.{u, v}} (P : Set (Clause L)) (Q₀ : Query L)
    (R : SelectionRule P Q₀) : Prop :=
  ∀ d hd hne, (R d hd hne).val = 0

/-- **Independence of the selection rule.** For a definite logic program `P` and finite
ordered query `Q₀`, every successful SLD derivation can be replaced, for any history-dependent
selection rule `R`, by a successful derivation via `R` of the same length and with exactly the
same computed answer substitution restricted to `Var(Q₀)`.

Substitutions use the standard finite-support convention; terms are ordinary first-order
terms with a countably infinite supply of variables. Input clauses are consistently renamed
and standardized apart from the initial query and all earlier input clauses and substitutions.

Source: H. Strass (based on M. Thielscher's slides), *SLD Resolution*, Lecture 3 of
*Foundations of Logic Programming*, TU Dresden, 2026, definitions of SLD derivations and
Theorem 3.33, https://iccl.inf.tu-dresden.de/w/images/b/b2/FLP2026-03.pdf;
J. W. Lloyd, *Foundations of Logic Programming*, 2nd ed., Springer, 1987. -/
theorem_wanted exists_successful_via_selectionRule (L : FirstOrder.Language.{u, v})
    (P : Set (Clause L)) (Q₀ : Query L) (d : List (Step L)) (h : Successful P Q₀ d) :
    ∀ R : SelectionRule P Q₀, ∃ d' : List (Step L),
      Successful P Q₀ d' ∧ Via P Q₀ R d' ∧ d'.length = d.length ∧
        computedAnswer Q₀ d' = computedAnswer Q₀ d

end Cslib.LogicProgramming.SLD
