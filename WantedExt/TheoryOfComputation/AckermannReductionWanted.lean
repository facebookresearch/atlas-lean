/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Ackermann's reduction from uninterpreted functions to equality logic
-/
module

public import Batteries.Util.ProofWanted

@[expose] public section

namespace Cslib.Logic.AckermannWanted

/-- Terms of quantifier-free equality logic with uninterpreted functions: variables and
applications of uninterpreted function symbols to the correct number of arguments. -/
inductive UFTerm (α : Type) (Fun : Type) (arity : Fun → Nat) : Type
  /-- A variable. -/
  | var (a : α) : UFTerm α Fun arity
  /-- Application of the function symbol `f` to `arity f` argument terms. -/
  | func (f : Fun) (args : Fin (arity f) → UFTerm α Fun arity) : UFTerm α Fun arity

/-- Quantifier-free formulas of equality logic with uninterpreted functions: equality,
falsum and implication (negation, conjunction and disjunction are definable). -/
inductive UFFormula (α : Type) (Fun : Type) (arity : Fun → Nat) : Type
  /-- Falsum. -/
  | falsum : UFFormula α Fun arity
  /-- Equality of two terms. -/
  | equal (s t : UFTerm α Fun arity) : UFFormula α Fun arity
  /-- Implication. -/
  | imp (φ ψ : UFFormula α Fun arity) : UFFormula α Fun arity

/-- Quantifier-free formulas of pure equality logic over variables `β`: equality,
falsum and implication, with no function symbols. -/
inductive EqFormula (β : Type) : Type
  /-- Falsum. -/
  | falsum : EqFormula β
  /-- Equality of two variables. -/
  | equal (s t : β) : EqFormula β
  /-- Implication. -/
  | imp (φ ψ : EqFormula β) : EqFormula β

/-- Truth, as `falsum ⟹ falsum`. -/
def EqFormula.tru {β : Type} : EqFormula β := EqFormula.imp EqFormula.falsum EqFormula.falsum

/-- Conjunction by de Morgan: `φ ∧ ψ` is `¬(φ → ¬ψ)`. -/
def EqFormula.and {β : Type} (φ ψ : EqFormula β) : EqFormula β :=
  EqFormula.imp (EqFormula.imp φ (EqFormula.imp ψ EqFormula.falsum)) EqFormula.falsum

/-- Finite conjunction of a list of formulas (`tru` for the empty list). -/
def EqFormula.conj {β : Type} : List (EqFormula β) → EqFormula β
  | [] => EqFormula.tru
  | φ :: rest => EqFormula.and φ (EqFormula.conj rest)

/-- Evaluation of a term in a domain `D`, given interpretations `F` of the function
symbols and an assignment `v` of the variables. -/
def UFTerm.eval {α Fun D : Type} {arity : Fun → Nat}
    (F : ∀ f : Fun, (Fin (arity f) → D) → D) (v : α → D) :
    UFTerm α Fun arity → D
  | UFTerm.var a => v a
  | UFTerm.func f args => F f fun i => UFTerm.eval F v (args i)

/-- Truth of a formula with uninterpreted functions in a domain `D`. -/
def UFFormula.realize {α Fun D : Type} {arity : Fun → Nat}
    (F : ∀ f : Fun, (Fin (arity f) → D) → D) (v : α → D) :
    UFFormula α Fun arity → Prop
  | UFFormula.falsum => False
  | UFFormula.equal s t => UFTerm.eval F v s = UFTerm.eval F v t
  | UFFormula.imp φ ψ => UFFormula.realize F v φ → UFFormula.realize F v ψ

/-- Truth of a pure equality-logic formula under a variable assignment. -/
def EqFormula.realize {β D : Type} (v : β → D) : EqFormula β → Prop
  | EqFormula.falsum => False
  | EqFormula.equal s t => v s = v t
  | EqFormula.imp φ ψ => EqFormula.realize v φ → EqFormula.realize v ψ

/-- Validity of a formula with uninterpreted functions: true in every nonempty domain
under every interpretation of the function symbols and every variable assignment. -/
def UFValid {α Fun : Type} {arity : Fun → Nat} (φ : UFFormula α Fun arity) : Prop :=
  ∀ (D : Type) (_ : Nonempty D) (F : ∀ f : Fun, (Fin (arity f) → D) → D)
    (v : α → D), UFFormula.realize F v φ

/-- Satisfiability of a formula with uninterpreted functions: true in some nonempty
domain under some interpretation of the function symbols and some assignment. -/
def UFSat {α Fun : Type} {arity : Fun → Nat} (φ : UFFormula α Fun arity) : Prop :=
  ∃ (D : Type) (_ : Nonempty D) (F : ∀ f : Fun, (Fin (arity f) → D) → D)
    (v : α → D), UFFormula.realize F v φ

/-- Validity of a pure equality-logic formula: true in every nonempty domain under
every variable assignment. -/
def EqValid {β : Type} (ψ : EqFormula β) : Prop :=
  ∀ (D : Type) (_ : Nonempty D) (v : β → D), EqFormula.realize v ψ

/-- Satisfiability of a pure equality-logic formula: true in some nonempty domain
under some variable assignment. -/
def EqSat {β : Type} (ψ : EqFormula β) : Prop :=
  ∃ (D : Type) (_ : Nonempty D) (v : β → D), EqFormula.realize v ψ

/-- Flattening of a term: every application node `t` is replaced by the fresh variable
`Sum.inr t`, indexed by the whole subterm, so distinct from every old variable
`Sum.inl a`; variables are kept. -/
def UFTerm.flat {α Fun : Type} {arity : Fun → Nat} :
    UFTerm α Fun arity → α ⊕ UFTerm α Fun arity
  | UFTerm.var a => Sum.inl a
  | UFTerm.func f args => Sum.inr (UFTerm.func f args)

/-- Flattening of a formula, `φ^flat`: every application is replaced by its fresh
variable. -/
def UFFormula.flat {α Fun : Type} {arity : Fun → Nat} :
    UFFormula α Fun arity → EqFormula (α ⊕ UFTerm α Fun arity)
  | UFFormula.falsum => EqFormula.falsum
  | UFFormula.equal s t => EqFormula.equal (UFTerm.flat s) (UFTerm.flat t)
  | UFFormula.imp φ ψ => EqFormula.imp (UFFormula.flat φ) (UFFormula.flat ψ)

/-- All function-application subterms of a term, including the term itself when it is
an application. -/
def UFTerm.apps {α Fun : Type} {arity : Fun → Nat} :
    UFTerm α Fun arity → List (UFTerm α Fun arity)
  | UFTerm.var _ => []
  | UFTerm.func f args =>
      (UFTerm.func f args) :: (List.ofFn fun i => UFTerm.apps (args i)).flatten

/-- All function-application subterms occurring in a formula. -/
def UFFormula.apps {α Fun : Type} {arity : Fun → Nat} :
    UFFormula α Fun arity → List (UFTerm α Fun arity)
  | UFFormula.falsum => []
  | UFFormula.equal s t => UFTerm.apps s ++ UFTerm.apps t
  | UFFormula.imp φ ψ => UFFormula.apps φ ++ UFFormula.apps ψ

/-- Transport of an argument tuple along an equality of function symbols. -/
def transportArgs {α Fun : Type} {arity : Fun → Nat} {f g : Fun} (h : f = g)
    (targs : Fin (arity g) → UFTerm α Fun arity) :
    Fin (arity f) → UFTerm α Fun arity :=
  h ▸ targs

open Classical in
/-- The functional-consistency constraint for a pair of terms: for two applications
`f(s̄)` and `f(t̄)` of the same function symbol, `(⋀ᵢ s'ᵢ = t'ᵢ) → c = c'` where `s'ᵢ`
and `t'ᵢ` are the flattened arguments and `c`, `c'` the fresh variables of the two
applications; `none` for any other pair. -/
noncomputable def ackermannConstraint {α Fun : Type} {arity : Fun → Nat}
    (s t : UFTerm α Fun arity) : Option (EqFormula (α ⊕ UFTerm α Fun arity)) :=
  match s, t with
  | UFTerm.func f sargs, UFTerm.func g targs =>
      if h : f = g then
        some (EqFormula.imp
          (EqFormula.conj (List.ofFn fun i : Fin (arity f) =>
            EqFormula.equal (UFTerm.flat (sargs i))
              (UFTerm.flat (transportArgs h targs i))))
          (EqFormula.equal (Sum.inr s) (Sum.inr t)))
      else none
  | _, _ => none

/-- The functional-consistency constraints of a formula: one constraint for every pair
of application subterms of the same function symbol occurring in it. -/
noncomputable def UFFormula.ackermannConstraints {α Fun : Type} {arity : Fun → Nat}
    (φ : UFFormula α Fun arity) : List (EqFormula (α ⊕ UFTerm α Fun arity)) :=
  let apps := UFFormula.apps φ
  (apps.flatMap fun s => apps.map fun t => ackermannConstraint s t).filterMap id

/-- Ackermann's reduction from uninterpreted functions to equality logic: let `φ` be a
quantifier-free formula of equality logic with uninterpreted functions, let `φ^flat`
be the formula of pure equality logic obtained by replacing every application by a
fresh variable, and let the constraints be the functional-consistency implications
`(⋀ᵢ s'ᵢ = t'ᵢ) → c = c'` for every pair of applications of the same function symbol.
Then `φ` is valid exactly when the implication from the conjunction of all the
constraints to `φ^flat` is valid, and `φ^flat` together with the constraints is
satisfiable exactly when `φ` is. Domains are nonempty, as is standard.
Sources: D. Kroening and O. Strichman, Decision Procedures: An Algorithmic Point of
View, 2nd ed., Springer, 2016, and the authors' course slides for Chapter 4,
"Transforming UFs to Equality Logic using Ackermann's reduction",
`https://www.decision-procedures.org/slides/uf.pdf`; R. E. Bryant, S. German and
M. N. Velev, "Processor verification using efficient reductions of the logic of
uninterpreted functions to propositional logic", ACM Transactions on Computational
Logic 2(1):93-134, 2001, Section 4.3.1, `https://arxiv.org/abs/cs/9910014`. -/
public theorem_wanted ackermann_reduction {α Fun : Type} {arity : Fun → Nat}
    (φ : UFFormula α Fun arity) :
    (UFValid φ ↔
      EqValid (EqFormula.imp (EqFormula.conj φ.ackermannConstraints) φ.flat)) ∧
    (UFSat φ ↔
      EqSat (EqFormula.and φ.flat (EqFormula.conj φ.ackermannConstraints)))

end Cslib.Logic.AckermannWanted
