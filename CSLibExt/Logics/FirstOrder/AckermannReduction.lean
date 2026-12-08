/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.ModelTheory.Semantics

/-!
# Ackermann's reduction: formulas, flattening and functional-consistency constraints

Quantifier-free formulas of equality logic with uninterpreted functions are built here from the
terms `L.Term α` of a first-order language `L`, whose function symbols serve as the
uninterpreted functions and which are evaluated by `FirstOrder.Language.Term.realize`; no
relation symbol of `L` occurs in them. Ackermann's reduction replaces every application by a
fresh variable (`UFFormula.flat`) and adds, for every two applications of one function symbol,
the constraint that equal flattened arguments give equal results
(`UFFormula.ackermannConstraints`). The resulting formulas are formulas of pure equality logic
(`EqFormula`).

## Main definitions

* `UFFormula L α`, `EqFormula β`: formulas built from falsum, equality and implication.
* `UFValid`, `UFSat`, `EqValid`, `EqSat`: validity and satisfiability in nonempty domains.
* `Term.flat`, `UFFormula.flat`: flattening.
* `Term.apps`, `UFFormula.apps`: the application subterms of a term or formula.
* `ackermannConstraint`, `UFFormula.ackermannConstraints`: the functional-consistency
  constraints.

## Main results

* `EqFormula.realize_and`, `EqFormula.realize_conj`: conjunctions mean what they say.

## References

* D. Kroening and O. Strichman, *Decision Procedures: An Algorithmic Point of View*, 2nd ed.,
  Springer, 2016, Chapter 4.
* R. E. Bryant, S. German and M. N. Velev, "Processor verification using efficient reductions
  of the logic of uninterpreted functions to propositional logic", ACM Transactions on
  Computational Logic 2(1):93–134, 2001, Section 4.3.1.
-/

@[expose] public section

universe u v w

namespace Cslib.Logic.Ackermann

open FirstOrder FirstOrder.Language

/-- **Formula with uninterpreted functions**: a quantifier-free formula built from falsum,
equalities between terms `L.Term α` and implication; negation, conjunction and disjunction are
expressible. -/
inductive UFFormula (L : Language.{u, v}) (α : Type) : Type u where
  /-- Falsum. -/
  | falsum : UFFormula L α
  /-- Equality of two terms. -/
  | equal (s t : L.Term α) : UFFormula L α
  /-- Implication from the first formula to the second. -/
  | imp (φ ψ : UFFormula L α) : UFFormula L α

/-- **Formula of pure equality logic**: a quantifier-free formula over the variables `β`
built from falsum, equalities between variables and implication, with no function symbols. -/
inductive EqFormula (β : Type w) : Type w where
  /-- Falsum. -/
  | falsum : EqFormula β
  /-- Equality of two variables. -/
  | equal (s t : β) : EqFormula β
  /-- Implication from the first formula to the second. -/
  | imp (φ ψ : EqFormula β) : EqFormula β
  deriving DecidableEq

namespace EqFormula

variable {β : Type w}

/-- **Truth in pure equality logic**: falsum implies falsum. -/
def tru : EqFormula β := imp falsum falsum

/-- **Conjunction in pure equality logic**: `and φ ψ` is the negation of `φ → ¬ψ`, negation
being implication into falsum. -/
def and (φ ψ : EqFormula β) : EqFormula β :=
  imp (imp φ (imp ψ falsum)) falsum

/-- **Conjunction of a list in pure equality logic**: `tru` for the empty list, and `and` of
the head with the conjunction of the tail otherwise. -/
def conj : List (EqFormula β) → EqFormula β
  | [] => tru
  | φ :: rest => and φ (conj rest)

/-- **Truth of a pure equality-logic formula** under an assignment `v` of the variables in a
domain `D`: an equality holds when `v` gives its two variables the same value. -/
def Realize {D : Type*} (v : β → D) : EqFormula β → Prop
  | falsum => False
  | equal s t => v s = v t
  | imp φ ψ => Realize v φ → Realize v ψ

/-- **Truth is true**: `tru` holds under every assignment. -/
@[simp] theorem realize_tru {D : Type*} (v : β → D) : (tru : EqFormula β).Realize v :=
  fun h => h

/-- **Conjunction is conjunction**: `and φ ψ` holds exactly when `φ` and `ψ` hold. -/
@[simp] theorem realize_and {D : Type*} (v : β → D) (φ ψ : EqFormula β) :
    (and φ ψ).Realize v ↔ φ.Realize v ∧ ψ.Realize v := by
  simp only [and, Realize]
  tauto

/-- **List conjunction is conjunction**: `conj φs` holds exactly when every formula of `φs`
holds. -/
@[simp] theorem realize_conj {D : Type*} (v : β → D) (φs : List (EqFormula β)) :
    (conj φs).Realize v ↔ ∀ φ ∈ φs, φ.Realize v := by
  induction φs with
  | nil => simp [conj]
  | cons φ rest ih => simp [conj, ih]

end EqFormula

variable {L : Language.{u, v}} {α : Type}

/-- **Truth of a formula with uninterpreted functions** in an `L`-structure `D` under an
assignment `v` of the variables: an equality holds when both terms realize to the same
element. -/
def UFFormula.Realize {D : Type*} [L.Structure D] (v : α → D) : UFFormula L α → Prop
  | falsum => False
  | equal s t => s.realize v = t.realize v
  | imp φ ψ => Realize v φ → Realize v ψ

/-- **Validity with uninterpreted functions**: `φ` holds in every nonempty `L`-structure
under every assignment of the variables. -/
def UFValid (φ : UFFormula L α) : Prop :=
  ∀ (D : Type) [Nonempty D] [L.Structure D] (v : α → D), φ.Realize v

/-- **Satisfiability with uninterpreted functions**: `φ` holds in some nonempty `L`-structure
under some assignment of the variables. -/
def UFSat (φ : UFFormula L α) : Prop :=
  ∃ (D : Type) (_ : Nonempty D) (_ : L.Structure D) (v : α → D), φ.Realize v

/-- **Validity in pure equality logic**: `ψ` holds under every assignment of its variables into
every nonempty domain. -/
def EqValid {β : Type w} (ψ : EqFormula β) : Prop :=
  ∀ (D : Type) [Nonempty D] (v : β → D), ψ.Realize v

/-- **Satisfiability in pure equality logic**: `ψ` holds under some assignment of its variables
into some nonempty domain. -/
def EqSat {β : Type w} (ψ : EqFormula β) : Prop :=
  ∃ (D : Type) (_ : Nonempty D) (v : β → D), ψ.Realize v

/-- **Flattening of a term**: a variable `a` stays the old variable `Sum.inl a`, and an
application `t` becomes the fresh variable `Sum.inr t`, indexed by the whole application. -/
def Term.flat : L.Term α → α ⊕ L.Term α
  | .var a => .inl a
  | .func f ts => .inr (.func f ts)

/-- **Flattening of a formula**: both sides of every equality are flattened (`Term.flat`);
falsum and implication are kept. -/
def UFFormula.flat : UFFormula L α → EqFormula (α ⊕ L.Term α)
  | falsum => .falsum
  | equal s t => .equal (Term.flat s) (Term.flat t)
  | imp φ ψ => .imp (flat φ) (flat ψ)

/-- **Application subterms of a term**: the term itself when it is an application, followed
by the application subterms of its arguments in order; none for a variable. -/
def Term.apps : L.Term α → List (L.Term α)
  | .var _ => []
  | .func f ts => .func f ts :: (List.ofFn fun i => apps (ts i)).flatten

/-- **Application subterms of a formula**: those of both sides of every equality, in order. -/
def UFFormula.apps : UFFormula L α → List (L.Term α)
  | falsum => []
  | equal s t => Term.apps s ++ Term.apps t
  | imp φ ψ => apps φ ++ apps ψ

variable [∀ n, DecidableEq (L.Functions n)]

/-- **Functional-consistency constraint of two terms**: for two applications `f(s₁, …, sₙ)`
and `f(t₁, …, tₙ)` of the same function symbol, the implication from the conjunction of the
equalities between the flattened arguments `Term.flat sᵢ` and `Term.flat tᵢ` to the equality
of the fresh variables of the two applications; `none` for any other pair of terms. -/
def ackermannConstraint (s t : L.Term α) : Option (EqFormula (α ⊕ L.Term α)) :=
  match s, t with
  | .func (l := n) f ss, .func (l := m) g ts =>
      if h : (⟨n, f⟩ : Σ k, L.Functions k) = ⟨m, g⟩ then
        some (.imp
          (EqFormula.conj (List.ofFn fun i : Fin n =>
            .equal (Term.flat (ss i)) (Term.flat (ts (Fin.cast (congrArg Sigma.fst h) i)))))
          (.equal (.inr s) (.inr t)))
      else none
  | _, _ => none

/-- **Functional-consistency constraints of a formula**: `ackermannConstraint s t` for every
ordered pair `(s, t)` of application subterms of `φ` (`UFFormula.apps`) with the same function
symbol, a pair of one application with itself included. -/
def UFFormula.ackermannConstraints (φ : UFFormula L α) : List (EqFormula (α ⊕ L.Term α)) :=
  (φ.apps.flatMap fun s => φ.apps.map fun t => ackermannConstraint s t).filterMap id

end Cslib.Logic.Ackermann
