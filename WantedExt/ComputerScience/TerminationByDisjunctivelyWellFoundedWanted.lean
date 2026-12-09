/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Nat.Notation
public import Mathlib.Logic.Function.Defs
public import Mathlib.Logic.Relation

/-!
# Termination by disjunctively well-founded transition invariants

A program transition relation terminates from every initial state if and only if
it has a disjunctively well-founded transition invariant: a finite union of
well-founded relations covering the transitive closure on reachable states.
-/

public section

namespace WantedExt.ComputerScience.TerminationByDisjunctivelyWellFounded

def Reach {S : Type*} (R : S → S → Prop) (Init : S → Prop) (s : S) : Prop :=
  ∃ a, Init a ∧ Relation.ReflTransGen R a s

def IsTransitionInvariant {S : Type*} (R T : S → S → Prop) (Init : S → Prop) : Prop :=
  ∀ a b, Relation.TransGen R a b → Reach R Init a → Reach R Init b → T a b

def IsDisjunctivelyWellFounded {S : Type*} (T : S → S → Prop) : Prop :=
  ∃ (k : ℕ) (Tf : Fin k → S → S → Prop),
    (∀ l, WellFounded (Function.swap (Tf l))) ∧
    ∀ a b, T a b ↔ ∃ l, Tf l a b

def Terminates {S : Type*} (R : S → S → Prop) (Init : S → Prop) : Prop :=
  ¬ ∃ s : ℕ → S, Reach R Init (s 0) ∧ ∀ n, R (s n) (s (n + 1))

/-- **Termination by disjunctively well-founded transition invariants.** Let `R` be a
transition relation on states `S`, `Init` the initial states, and `Reach` the states
reachable from `Init` by finitely many `R`-steps (`Relation.ReflTransGen`, which includes
`Init` itself). A transition invariant is a relation `T` with `R⁺ ∩ (Reach × Reach) ⊆ T`,
where `R⁺` is `Relation.TransGen R`; it is disjunctively well-founded if it is a finite
union of well-founded relations. Well-foundedness is in the forward-chain sense of the
sources, so each disjunct enters `WellFounded` swapped (`Function.swap`), matching
`FiniteUnionNoTransitiveChain.no_infinite_transitive_chain_of_finite_union_wellFounded`,
the Ramsey step of the soundness direction. The program terminates from every initial
state — there is no infinite `R`-path from a reachable state — if and only if it has a
disjunctively well-founded transition invariant.

Sources: A. Podelski and A. Rybalchenko, "Transition invariants", _Proceedings of the
19th IEEE LICS_, 2004; D. Kroening, N. Sharygina, A. Tsitovich and C. M. Wintersteiger,
"Termination analysis with compositional transition invariants", _CAV 2010_, LNCS 6174,
Springer, 2010, Section 2, Definitions 2 and 3 and Theorem 1 (restating Podelski and
Rybalchenko), https://ora.ox.ac.uk/objects/uuid:8b2f349e-62ee-4785-ad4f-56171d542797;
S. Berardi, P. Oliva and S. Steila, "Proving termination of programs having transition
invariants of height ω", _Proceedings of the 15th Italian Conference on Theoretical
Computer Science (ICTCS 2014)_, CEUR Workshop Proceedings 1231, 2014, pp. 237–240,
https://ceur-ws.org/Vol-1231/short1.pdf, Section 1. -/
public theorem_wanted termination_by_disjunctively_well_founded_transition_invariant
    {S : Type*} (R : S → S → Prop) (Init : S → Prop) :
    Terminates R Init ↔
      ∃ T, IsTransitionInvariant R T Init ∧ IsDisjunctivelyWellFounded T

end WantedExt.ComputerScience.TerminationByDisjunctivelyWellFounded
