/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.GrammarConstraint

/-!
# GRAMMAR and REGULAR constraint tests

Concrete two-state partial automaton over `Bool` with one undefined family of
transitions, exercised on a two-variable scope with full domains.
-/

namespace CSLibExtTest.ComputerScience.GrammarConstraint

open Cslib.Algorithms.Lean.GrammarConstraint

/-- Two states; accepting state `1` has no outgoing transitions. -/
private def testDFA : PartialDFA Bool (Fin 2) where
  step := fun q a => if q = 0 then (if a = false then some 0 else some 1) else none
  start := 0
  accept := {1}

/-- Exact table of the two defined transitions. -/
private def testTransitions : Finset (Fin 2 × Bool × Fin 2) :=
  {(0, false, 0), (0, true, 1)}

private theorem testHtransitions :
    ∀ q a q', (q, a, q') ∈ testTransitions ↔ testDFA.step q a = some q' := by
  decide

/-- Full domains on two variables. -/
private def testDomains : Fin 2 → Finset Bool := fun _ => {false, true}

/-- Assignment spelling `[false, true]`. -/
private def testAssignment : Fin 2 → Bool := fun i => if i = 0 then false else true

private theorem testCard : testTransitions.card = 2 := by
  decide

example : productionCount (testDFA.transitionGrammar testTransitions) ≤ 4 := by
  obtain ⟨_, _, _, _, _, hF, _, _, _⟩ := grammar_regular_constraints testDFA testTransitions testHtransitions
  have hcard := testCard
  omega

example : symbolSize (testDFA.transitionGrammar testTransitions) ≤ 10 := by
  obtain ⟨_, _, _, _, _, _, hG, _, _⟩ := grammar_regular_constraints testDFA testTransitions testHtransitions
  have hcard := testCard
  omega

example : [false, true] ∈ (testDFA.transitionGrammar testTransitions).language ↔
    [false, true] ≠ [] ∧ [false, true] ∈ testDFA.accepts := by
  obtain ⟨_, _, _, _, _, _, _, hH, _⟩ := grammar_regular_constraints testDFA testTransitions testHtransitions
  exact hH [false, true]

example : ([] : List Bool) ∈ (testDFA.transitionGrammar testTransitions).language ↔
    ([] : List Bool) ≠ [] ∧ ([] : List Bool) ∈ testDFA.accepts := by
  obtain ⟨_, _, _, _, _, _, _, hH, _⟩ := grammar_regular_constraints testDFA testTransitions testHtransitions
  exact hH []

example : GrammarSatisfies (testDFA.transitionGrammar testTransitions) testDomains
    testAssignment ↔
    RegularSatisfies testDFA.complete testDomains testAssignment := by
  obtain ⟨_, _, _, _, _, _, _, _, hI⟩ := grammar_regular_constraints testDFA testTransitions testHtransitions
  exact (hI 2 (by decide) testDomains).1 testAssignment

example : GrammarSupports (testDFA.transitionGrammar testTransitions) testDomains 0
    false ↔
    RegularSupports testDFA.complete testDomains 0 false := by
  obtain ⟨_, _, _, _, _, _, _, _, hI⟩ := grammar_regular_constraints testDFA testTransitions testHtransitions
  exact (hI 2 (by decide) testDomains).2 0 false

example : testDFA.complete.accepts = testDFA.accepts := by
  obtain ⟨_, hB, _, _, _, _, _, _, _⟩ := grammar_regular_constraints testDFA testTransitions testHtransitions
  exact hB

example : (∀ r ∈ (testDFA.transitionGrammar testTransitions).rules, r.output ≠ []) ∧
    ([] : List Bool) ∉ (testDFA.transitionGrammar testTransitions).language := by
  obtain ⟨_, _, _, hD, hE, _, _, _, _⟩ := grammar_regular_constraints testDFA testTransitions testHtransitions
  exact hD _ hE

end CSLibExtTest.ComputerScience.GrammarConstraint
