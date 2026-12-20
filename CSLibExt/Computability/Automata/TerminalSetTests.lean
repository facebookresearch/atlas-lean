/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.NFA
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-! # Terminal-set tests for nondeterministic automata -/

@[expose] public section
namespace TerminalTests

/-- **A subset automaton with a chosen final-set predicate.**
After the input word has been read, test its entire reachable set against the predicate.
The predicate may be any test on sets of states. Empty reachable sets are tested literally,
without a requirement that any run survive.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
Exercise 2(a–c), pp. 15–16,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This is the
deterministic subset construction with a new final-state test. -/
def detector {A Q : Type*} (M : NFA A Q) (P : Set Q → Prop) : DFA A (Set Q) :=
  { M.toDFA with accept := {S | P S} }

/-- **A relation-letter NFA whose exact-target language distinguishes every subset.**
A letter is an arbitrary transition relation on $Q$. Start at $s$ and use no final states.
Each letter sends each state to its prescribed successor set. Ordinary existential NFA
acceptance is empty here, but exact agreement with the final set tests whether all runs die.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
Exercise 2(a–c), pp. 15–16,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This separating
family is constructed here for the exercise's equality test. -/
def relationMachine {Q : Type*} (s : Q) : NFA (Q → Set Q) Q :=
  ⟨fun q a => a q,{s},∅⟩

/-- **Every subset is reachable and separately observable under the empty-target test.**
For a chosen start state, a single constant-relation letter reaches any prescribed subset.
A letter retaining only paths through a chosen state tells whether that state was present.
Consequently all subsets have different continuation languages, including the empty one.
For $n$ states the construction therefore needs all $2^n$ reachable classes.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
Exercise 2(a–c), pp. 15–16,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The access letters
and one-letter separating probes are supplied here. -/
theorem separates {Q : Type*} (s : Q) :
    let D := detector (relationMachine s) (· = ∅)
    (∀ S : Set Q, ∃ a, D.eval [a] = S) ∧ Function.Injective D.acceptsFrom := by
  classical
  let M := relationMachine s
  constructor
  · intro S; refine ⟨fun _ => S,?_⟩
    change M.stepSet {s} _ = S; rw [NFA.stepSet_singleton]; rfl
  · intro U V eq; ext q
    let a : Q → Set Q := fun r => if r = q then {s} else ∅
    have probe (T : Set Q) : [a] ∈ (detector M (· = ∅)).acceptsFrom T ↔ q ∉ T := by
      change M.stepSet T a = ∅ ↔ _; rw [Set.eq_empty_iff_forall_notMem]
      simp [NFA.mem_stepSet,M,relationMachine,a]
    have same := Set.ext_iff.mp eq [a]
    exact not_iff_not.mp ((probe U).symm.trans (same.trans (probe V)))

end TerminalTests
