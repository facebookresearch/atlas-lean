/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Foundations.Unification.Ranked
public import Mathlib.ModelTheory.Semantics
import Mathlib.Data.Finset.Union

/-! # Soundness of first-order binary resolution and factoring -/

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
  | .rel r args => Language.Relations.formula r args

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

/-- Closure of a collection of first-order clauses under binary resolution, same-sign factoring,
and bijective variable renaming. Each selected occurrence is put at the head of its premise by
the list permutation premises; no other occurrence is removed. -/
inductive Derivable (S : Set (Clause L)) : Clause L → Prop where
  | premise {C : Clause L} : C ∈ S → Derivable S C
  | resolve {P Q C D : Clause L} {a b : Atom L} {σ : Substitution L} :
      Derivable S P → Derivable S Q →
      P.Perm ((true, a) :: C) → Q.Perm ((false, b) :: D) → Apart C D a b → a.IsMGU b σ →
      Derivable S (substClause σ (C ++ D))
  | factor {P C : Clause L} {a b : Atom L} {sign : Bool} {σ : Substitution L} :
      Derivable S P → P.Perm ((sign, a) :: (sign, b) :: C) → a.IsMGU b σ →
      Derivable S (substClause σ ((sign, a) :: C))
  | rename {C : Clause L} (ρ : Equiv.Perm ℕ) :
      Derivable S C → Derivable S (substClause (fun x => .var (ρ x)) C)

/-- **Soundness of first-order binary resolution and factoring.** In every nonempty structure,
if standardized-apart clauses `C ∨ a` and `D ∨ ¬b` both hold universally, then their binary
resolvent `σ(C ∨ D)` holds universally whenever `σ` is an MGU of `a` and `b`. If two literal
occurrences of a universally true clause have the same sign and their atoms unify by `σ`,
the factor obtained by dropping one of them and applying `σ` is universally true. Consequently,
a set of clauses from which the empty clause is derivable by these rules and variable renaming
has no nonempty model. This is soundness, not refutational completeness.

Sources: U. Waldmann, *Automated Reasoning*, 2019/20, §3.11, Proposition 3.32;
J. A. Robinson, *A machine-oriented logic based on the resolution principle*, JACM 12(1), 1965;
M. Fitting, *First-Order Logic and Automated Theorem Proving*, 2nd ed., Springer, 1996. -/
theorem_wanted binaryResolutionAndFactoring_sound (M : Type w) [L.Structure M] [Nonempty M] :
    (∀ (C D : Clause L) (a b : Atom L) (σ : Substitution L),
      Apart C D a b → a.IsMGU b σ →
      Clause.ValidIn M ((true, a) :: C) → Clause.ValidIn M ((false, b) :: D) →
      Clause.ValidIn M (substClause σ (C ++ D))) ∧
    (∀ (C : Clause L) (a b : Atom L) (sign : Bool) (σ : Substitution L),
      a.IsMGU b σ → Clause.ValidIn M ((sign, a) :: (sign, b) :: C) →
      Clause.ValidIn M (substClause σ ((sign, a) :: C))) ∧
    ∀ S : Set (Clause L), Derivable S [] → ¬ ∀ C ∈ S, Clause.ValidIn M C

end Cslib.FirstOrderResolution
