/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Automata.Tree.BottomUp
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sigma

/-!
# Bottom-up finite tree automata

Finite transitions, runs, acceptance, recognizable languages and deterministic-run uniqueness
for the existing bottom-up tree-automaton model.
-/

@[expose] public section

namespace Cslib.BottomUpFiniteTreeAutomataWanted

open FirstOrder
open Cslib.Automata
open Cslib.Unification.FirstOrderTerms (Symbol)

/-- **Bottom-up finite tree automata.** Over a finite ranked alphabet, an automaton has
finitely many states, final states and transitions. Its ground terms are the finite terms
`L.Term Empty`; a run labels their positions and obeys the transition relation at every node,
including nullary nodes. A term is accepted exactly when a run labels its root by a final
state. A language is recognizable exactly when it is the language of some finite-state
bottom-up automaton. Determinism means that a symbol and ordered child-state tuple allow at
most one target state, and implies at most one run on each ground term. Missing transitions
are allowed, and neither a nullary symbol nor a successful run is assumed.

Source: H. Comon, M. Dauchet, R. Gilleron, F. Jacquemard, D. Lugiez, C. Löding,
S. Tison and M. Tommasi, *Tree Automata Techniques and Applications* (2008),
Section 1.1, <https://inria.hal.science/hal-03367725>. -/
public theorem_wanted bottom_up_finite_tree_automata_wanted
    (L : Language) [Finite (Symbol L)] (Q : Type*) [Finite Q]
    (A : BottomUpTreeAutomaton L Q) :
    (A.final.Finite ∧
      {rule : Σ f : Symbol L, (Fin f.1 → Q) × Q |
        A.step rule.1.2 rule.2.1 rule.2.2}.Finite) ∧
    (∀ (n : ℕ) (f : L.Functions n) (ts : Fin n → L.Term Empty)
      (r : GroundTreePosition (.func f ts) → Q),
      A.IsRun (.func f ts) r ↔
        A.step f (fun i ↦ r (.child i .root)) (r .root) ∧
          ∀ i, A.IsRun (ts i) (fun p ↦ r (.child i p))) ∧
    (∀ t : L.Term Empty,
      t ∈ A.language ↔ ∃ r : GroundTreePosition t → Q,
        A.IsRun t r ∧ r .root ∈ A.final) ∧
    (∀ K : Set (L.Term Empty),
      BottomUpTreeAutomaton.IsRecognizable K ↔
        ∃ (S : Type) (_ : Finite S) (B : BottomUpTreeAutomaton L S), B.language = K) ∧
    (A.Deterministic ↔ ∀ (n : ℕ) (f : L.Functions n) (qs : Fin n → Q)
      (q q' : Q), A.step f qs q → A.step f qs q' → q = q') ∧
    (A.Deterministic → ∀ (t : L.Term Empty) (r s : GroundTreePosition t → Q),
      A.IsRun t r → A.IsRun t s → r = s)

end Cslib.BottomUpFiniteTreeAutomataWanted
