/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Unification.Ranked
public import Mathlib.ModelTheory.Semantics
import Mathlib.Data.Finset.Union

/-! # First-order binary resolution and factoring

Clauses are lists of signed first-order atoms. The rule premises select literal occurrences by
permutation, so identical unselected occurrences remain in the conclusion. Binary resolution
standardizes the two premises apart, and factoring selects literals of one sign. See U. Waldmann,
*Automated Reasoning*, 2019/20, §3.11, for the first-order calculus.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.FirstOrderResolution

open FirstOrder
open Cslib.Unification.FirstOrderTerms (Substitution)

universe u v w

/-- Atomic formulas with natural-numbered variables in an arity-indexed first-order language. -/
inductive Atom (L : Language.{u, v}) where
  | equal (s t : L.Term ℕ)
  | rel {n : ℕ} (r : L.Relations n) (args : Fin n → L.Term ℕ)

variable {L : Language.{u, v}}

/-- Apply a simultaneous substitution to every term of an atom. -/
def Atom.subst (σ : Substitution L) : Atom L → Atom L
  | .equal s t => .equal (s.subst σ) (t.subst σ)
  | .rel r args => .rel r (fun i => (args i).subst σ)

/-- The finite set of variables occurring in the terms of an atom. -/
def Atom.vars : Atom L → Finset ℕ
  | .equal s t => s.varFinset ∪ t.varFinset
  | .rel _ args => Finset.univ.biUnion fun i => (args i).varFinset

/-- Interpret an atom as a formula of the same first-order language. -/
def Atom.toFormula : Atom L → L.Formula ℕ
  | .equal s t => s.equal t
  | .rel r args => r.formula args

/-- A substitution is a most general unifier of two atoms if it unifies them syntactically and
all unifiers factor through it by further term substitution. -/
def Atom.IsMGU (a b : Atom L) (σ : Substitution L) : Prop :=
  a.subst σ = b.subst σ ∧
    ∀ τ : Substitution L, a.subst τ = b.subst τ →
      ∃ ρ : Substitution L, ∀ x, (σ x).subst ρ = τ x

/-- A signed atom, with `true` for an unnegated occurrence and `false` for a negated one. -/
abbrev Literal (L : Language.{u, v}) := Bool × Atom L

/-- A clause is a finite disjunction of literal occurrences, represented by a list. -/
abbrev Clause (L : Language.{u, v}) := List (Literal L)

/-- Apply a term substitution throughout a clause without changing the signs. -/
def substClause (σ : Substitution L) (C : Clause L) : Clause L :=
  C.map fun l => (l.1, l.2.subst σ)

/-- The variables of a clause are the union of the variables of its literal occurrences. -/
def clauseVars : Clause L → Finset ℕ
  | [] => ∅
  | l :: C => l.2.vars ∪ clauseVars C

/-- Satisfaction of the universal closure of a clause in the given structure.
The empty clause is the empty disjunction. -/
def Clause.ValidIn (M : Type w) [L.Structure M] (C : Clause L) : Prop :=
  ∀ e : ℕ → M, ∃ l ∈ C,
    if l.1 then l.2.toFormula.Realize e else ¬ l.2.toFormula.Realize e

/-- The two premises of binary resolution, with opposite signs on the pivot atoms, are
standardized apart before unifying those atoms. -/
def Apart (C D : Clause L) (a b : Atom L) : Prop :=
  Disjoint (clauseVars ((true, a) :: C)) (clauseVars ((false, b) :: D))

/-- A factoring step selects two occurrences of one sign whose atoms have an MGU, drops the
second selected occurrence, and applies that MGU to all remaining literals. -/
inductive FactorStep : Clause L → Clause L → Prop where
  | intro {P C : Clause L} {a b : Atom L} {sign : Bool} {σ : Substitution L} :
      P.Perm ((sign, a) :: (sign, b) :: C) → a.IsMGU b σ →
      FactorStep P (substClause σ ((sign, a) :: C))

/-- Closure of a collection of first-order clauses under binary resolution, same-sign factoring,
and bijective variable renaming. -/
inductive Derivable (S : Set (Clause L)) : Clause L → Prop where
  | premise {C : Clause L} : C ∈ S → Derivable S C
  | resolve {P Q C D : Clause L} {a b : Atom L} {σ : Substitution L} :
      Derivable S P → Derivable S Q →
      P.Perm ((true, a) :: C) → Q.Perm ((false, b) :: D) → Apart C D a b → a.IsMGU b σ →
      Derivable S (substClause σ (C ++ D))
  | factor {P Q : Clause L} : Derivable S P → FactorStep P Q → Derivable S Q
  | rename {C : Clause L} (ρ : Equiv.Perm ℕ) :
      Derivable S C → Derivable S (substClause (fun x => .var (ρ x)) C)

section Soundness

open FirstOrder.Language

variable {M : Type w} [L.Structure M]

private abbrev Sat (e : ℕ → M) (l : Literal L) : Prop :=
  if l.1 then l.2.toFormula.Realize e else ¬ l.2.toFormula.Realize e

private abbrev substVal (σ : Substitution L) (e : ℕ → M) : ℕ → M :=
  fun x => (σ x).realize e

-- The pinned Term.realize_subst lemma provides the term calculation, in both atom cases.
private abbrev AtomTransport (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∀ (σ : Substitution L) (e : ℕ → M) (a : Atom L),
    (a.subst σ).toFormula.Realize e ↔ a.toFormula.Realize (substVal σ e)

-- Use the pinned Formula.realize_equal API for equations. For relations, the constructor
-- reductions are the ones used in the term-model proof in FirstOrder/Completeness.lean.
private theorem atom_transport : AtomTransport L M := by
  intro σ e a
  cases a with
  | equal s t =>
    simp only [Atom.subst, Atom.toFormula, Formula.realize_equal, Term.realize_subst,
      substVal, Function.comp_def]
  | rel r args =>
    simp only [Atom.subst, Atom.toFormula, Relations.formula, Formula.Realize,
      BoundedFormula.Realize, Term.realize_relabel, Term.realize_subst, Function.comp_def,
      substVal] <;> rfl

private theorem sat_subst (transport : AtomTransport L M) (σ : Substitution L)
    (e : ℕ → M) (l : Literal L) :
    Sat e (l.1, l.2.subst σ) ↔ Sat (substVal σ e) l := by
  rcases l with ⟨s, a⟩
  cases s
  · simpa [Sat] using not_congr (transport σ e a)
  · simpa [Sat] using transport σ e a

private theorem sat_into_subst (transport : AtomTransport L M) {σ : Substitution L}
    {e : ℕ → M} {C : Clause L} {l : Literal L} (hl : l ∈ C)
    (hs : Sat (substVal σ e) l) : ∃ z ∈ substClause σ C, Sat e z := by
  refine ⟨(l.1, l.2.subst σ), ?_, (sat_subst transport σ e l).mpr hs⟩
  exact List.mem_map.mpr ⟨l, hl, rfl⟩

private theorem valid_subst (transport : AtomTransport L M) (σ : Substitution L)
    {C : Clause L} (hC : Clause.ValidIn M C) : Clause.ValidIn M (substClause σ C) := by
  intro e
  obtain ⟨l, hl, hs⟩ := hC (substVal σ e)
  exact sat_into_subst transport hl hs

private theorem valid_perm {C D : Clause L} (h : C.Perm D)
    (hC : Clause.ValidIn M C) : Clause.ValidIn M D := by
  intro e
  obtain ⟨l, hl, hs⟩ := hC e
  exact ⟨l, h.mem_iff.mp hl, hs⟩

private theorem resolve_valid (transport : AtomTransport L M) {C D : Clause L}
    {a b : Atom L} {σ : Substitution L} (hσ : a.subst σ = b.subst σ)
    (hC : Clause.ValidIn M ((true, a) :: C)) (hD : Clause.ValidIn M ((false, b) :: D)) :
    Clause.ValidIn M (substClause σ (C ++ D)) := by
  intro e
  obtain ⟨l, hl, hls⟩ := hC (substVal σ e)
  rcases List.mem_cons.mp hl with rfl | hl
  · obtain ⟨r, hr, hrs⟩ := hD (substVal σ e)
    rcases List.mem_cons.mp hr with rfl | hr
    · have hpos := (transport σ e a).mpr (show a.toFormula.Realize (substVal σ e) from hls)
      have hneg := (not_congr (transport σ e b)).mpr
        (show ¬ b.toFormula.Realize (substVal σ e) from hrs)
      rw [hσ] at hpos
      exact (hneg hpos).elim
    · exact sat_into_subst transport (List.mem_append.mpr (Or.inr hr)) hrs
  · exact sat_into_subst transport (List.mem_append.mpr (Or.inl hl)) hls

private theorem factor_valid (transport : AtomTransport L M) {C : Clause L}
    {a b : Atom L} {sign : Bool} {σ : Substitution L} (hσ : a.subst σ = b.subst σ)
    (hC : Clause.ValidIn M ((sign, a) :: (sign, b) :: C)) :
    Clause.ValidIn M (substClause σ ((sign, a) :: C)) := by
  intro e
  obtain ⟨l, hl, hls⟩ := hC (substVal σ e)
  rcases List.mem_cons.mp hl with rfl | hl
  · exact sat_into_subst transport (List.mem_cons.mpr (Or.inl rfl)) hls
  · rcases List.mem_cons.mp hl with rfl | hl
    · have hs : Sat e (sign, a.subst σ) := by
        rw [hσ]
        exact (sat_subst transport σ e (sign, b)).mpr hls
      refine ⟨(sign, a.subst σ), ?_, hs⟩
      exact List.mem_map.mpr ⟨(sign, a), List.mem_cons.mpr (Or.inl rfl), rfl⟩
    · exact sat_into_subst transport (List.mem_cons.mpr (Or.inr hl)) hls

private theorem factor_step_valid (transport : AtomTransport L M) {P Q : Clause L}
    (step : FactorStep P Q) : Clause.ValidIn M P → Clause.ValidIn M Q := by
  cases step with
  | intro hperm hmgu =>
    intro hP
    exact factor_valid transport hmgu.1 (valid_perm hperm hP)

private theorem derivable_valid (transport : AtomTransport L M) {S : Set (Clause L)}
    (hS : ∀ C ∈ S, Clause.ValidIn M C) {C : Clause L} (d : Derivable S C) :
    Clause.ValidIn M C := by
  induction d with
  | premise h => exact hS _ h
  | resolve _ _ hP hQ _ hmgu ihP ihQ =>
    exact resolve_valid transport hmgu.1 (valid_perm hP ihP) (valid_perm hQ ihQ)
  | factor _ step ih => exact factor_step_valid transport step ih
  | rename ρ _ ih => exact valid_subst transport (fun x => .var (ρ x)) ih

private theorem empty_refutation (transport : AtomTransport L M) [Nonempty M]
    {S : Set (Clause L)} (d : Derivable S []) : ¬ ∀ C ∈ S, Clause.ValidIn M C := by
  intro hS
  obtain ⟨m⟩ := (inferInstance : Nonempty M)
  obtain ⟨l, hl, _⟩ := derivable_valid transport hS d (fun _ => m)
  simpa using hl

end Soundness

/-- **Soundness of first-order binary resolution and factoring.** In every nonempty structure,
if standardized-apart clauses `C ∨ a` and `D ∨ ¬b` both hold universally, then their binary
resolvent `σ(C ∨ D)` holds universally whenever `σ` is an MGU of `a` and `b`. If two literal
occurrences of a universally true clause have the same sign and `σ` is an MGU of their atoms,
the factor obtained by dropping one of them and applying `σ` is universally true. Consequently,
a set of clauses from which the empty clause is derivable by these rules and variable renaming
has no nonempty model. This is soundness, not refutational completeness.

Sources: U. Waldmann, *Automated Reasoning*, 2019/20, §3.11, Proposition 3.32;
J. A. Robinson, *A machine-oriented logic based on the resolution principle*, JACM 12(1), 1965;
M. Fitting, *First-Order Logic and Automated Theorem Proving*, 2nd ed., Springer, 1996. -/
theorem binaryResolutionAndFactoring_sound (M : Type w) [L.Structure M] [Nonempty M] :
    (∀ (C D : Clause L) (a b : Atom L) (σ : Substitution L),
      Apart C D a b → a.IsMGU b σ →
      Clause.ValidIn M ((true, a) :: C) → Clause.ValidIn M ((false, b) :: D) →
      Clause.ValidIn M (substClause σ (C ++ D))) ∧
    (∀ (C : Clause L) (a b : Atom L) (sign : Bool) (σ : Substitution L),
      a.IsMGU b σ → Clause.ValidIn M ((sign, a) :: (sign, b) :: C) →
      Clause.ValidIn M (substClause σ ((sign, a) :: C))) ∧
    ∀ S : Set (Clause L), Derivable S [] → ¬ ∀ C ∈ S, Clause.ValidIn M C := by
  refine ⟨?_, ?_, ?_⟩
  · intro C D a b σ _ hmgu hC hD
    exact resolve_valid atom_transport hmgu.1 hC hD
  · intro C a b sign σ hmgu hC
    exact factor_valid atom_transport hmgu.1 hC
  · intro S d
    exact empty_refutation atom_transport d

end Cslib.FirstOrderResolution
