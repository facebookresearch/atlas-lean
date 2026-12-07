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

end Cslib.FirstOrderResolution
