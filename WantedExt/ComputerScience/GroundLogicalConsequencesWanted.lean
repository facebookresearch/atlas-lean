/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.LogicProgramming.LeastHerbrandModel
public import CSLibExt.Logics.FirstOrder.TermGeneratedGroundInstances
public import Mathlib.ModelTheory.Satisfiability

@[expose] public section

namespace Cslib.LogicProgramming

open FirstOrder FirstOrder.Language

/-- A predicate symbol applied to terms; built-in equality is excluded. With variable type
`Empty`, these atoms form the Herbrand base. -/
structure PredicateAtom (L : Language) (α : Type*) where
  arity : ℕ
  symbol : L.Relations arity
  args : Fin arity → L.Term α

/-- The first-order formula of a predicate atom. -/
def PredicateAtom.toFormula {L : Language} {α : Type*} (A : PredicateAtom L α) :
    L.Formula α :=
  A.symbol.formula A.args

/-- Simultaneous substitution of terms for the variables of a predicate atom. -/
def PredicateAtom.subst {L : Language} {α β : Type*} (A : PredicateAtom L α)
    (σ : α → L.Term β) : PredicateAtom L β :=
  ⟨A.arity, A.symbol, fun i ↦ (A.args i).subst σ⟩

/-- A definite clause as nested implications from its body atoms to its head.
An empty body gives the head formula itself. -/
def DefiniteClause.toFormula {L : Language} {α : Type*}
    (c : DefiniteClause (PredicateAtom L α)) : L.Formula α :=
  (c.body.map PredicateAtom.toFormula).foldr BoundedFormula.imp c.head.toFormula

/-- A ground instance of a definite clause, using the same substitution in head and body. -/
def DefiniteClause.groundInstance {L : Language} {n : ℕ}
    (c : DefiniteClause (PredicateAtom L (Fin n))) (σ : Fin n → L.Term Empty) :
    DefiniteClause (PredicateAtom L Empty) :=
  ⟨c.head.subst σ, c.body.map (fun A ↦ A.subst σ)⟩

/-- All ground instances of a program whose clauses have finite variable contexts. -/
def groundInstances {L : Language}
    (P : Set (Σ n : ℕ, DefiniteClause (PredicateAtom L (Fin n)))) :
    Set (DefiniteClause (PredicateAtom L Empty)) :=
  {c | ∃ d ∈ P, ∃ σ : Fin d.1 → L.Term Empty, d.2.groundInstance σ = c}

/-- The theory of the universal closures of the clauses of a definite program. -/
def programTheory {L : Language}
    (P : Set (Σ n : ℕ, DefiniteClause (PredicateAtom L (Fin n)))) : L.Theory :=
  (fun d : Σ n : ℕ, DefiniteClause (PredicateAtom L (Fin n)) ↦
    (BoundedFormula.relabel Sum.inr d.2.toFormula).alls) '' P

/-- **Ground logical consequences of a definite program.** Let `P` be a possibly infinite
set of definite clauses over a first-order signature with at least one constant symbol.
Atoms are predicate applications without built-in equality, bodies are finite and may be empty,
and clauses are interpreted through their universal closures. If a ground atom belongs to
every Herbrand model of the ground instances of `P`, it is a logical consequence of `P`.
In particular, every atom in the least Herbrand model is a logical consequence. The least
Herbrand model is exactly the set of ground logical consequences. Here `⊨ᵇ` is ordinary
first-order semantic consequence in all nonempty models, without a term-generation restriction.

Sources: *Definite programs*, CSE 505 handout, 29 October 2008, slides 9, 10 and 13,
<http://www.cs.ru.nl/~herman/onderwijs/soflp2013/defpgms-handout.pdf>;
H. Strass, *Least Herbrand Models*, TU Dresden, 2026, Theorems 4.29 and 4.30;
M. H. van Emden and R. A. Kowalski, *The semantics of predicate logic as a programming language*,
J. ACM 23(4) (1976), Sections 4 and 5. -/
theorem_wanted groundConsequences_characterization {L : Language} [Nonempty L.Constants]
    (P : Set (Σ n : ℕ, DefiniteClause (PredicateAtom L (Fin n)))) :
    (∀ A : PredicateAtom L Empty,
      (∀ I : Set (PredicateAtom L Empty), IsModel (groundInstances P) I → A ∈ I) →
        programTheory P ⊨ᵇ A.toFormula) ∧
    (∀ A : PredicateAtom L Empty, A ∈ leastModel (groundInstances P) →
      programTheory P ⊨ᵇ A.toFormula) ∧
    leastModel (groundInstances P) =
      {A : PredicateAtom L Empty | programTheory P ⊨ᵇ A.toFormula}

end Cslib.LogicProgramming
