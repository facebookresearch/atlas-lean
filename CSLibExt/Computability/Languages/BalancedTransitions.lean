/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.DFA
public import CSLibExt.Algorithms.Lean.StringMatching.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-! # Changes of direction in binary words -/

@[expose] public section

namespace Cslib.Language

open Cslib.Algorithms.Lean.StringMatching (MatchAt occurrences)

private abbrev jumps (a b : Bool) (w : List Bool) := (occurrences [a, b] w).length

private theorem jumps_cons (a b u v : Bool) (w : List Bool) :
    jumps a b (u :: v :: w) = jumps a b (v :: w) + (if a = u ∧ b = v then 1 else 0) := by
  unfold jumps occurrences
  rw [List.length_cons (a := u), List.range_succ_eq_map, List.filter_cons, List.filter_map]
  have step (i : ℕ) : MatchAt [a, b] (u :: v :: w) (i + 1) ↔ MatchAt [a, b] (v :: w) i := by
    simp [MatchAt]
  have first : MatchAt [a, b] (u :: v :: w) 0 ↔ a = u ∧ b = v := by simp [MatchAt]
  simp only [Function.comp_def, decide_eq_true_eq, step, first]
  split <;> simp [*]

/-- **Transition counts telescope.** For a nonempty binary word beginning in $a$ and ending in
$b$, the count of $01$ plus the numeric value of $a$ equals the count of $10$ plus the value
of $b$. Each adjacent pair is counted at its starting offset.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 3, Exercises 1(l) and 4(y),
pp. 21 and 23, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>,
for the equal-count language. The endpoint identity is proved here. -/
theorem binary_transition_counts (a : Bool) (w : List Bool) :
    (occurrences [false, true] (a :: w)).length + a.toNat =
      (occurrences [true, false] (a :: w)).length + (w.getLastD a).toNat := by
  induction w generalizing a with
  | nil => cases a <;> decide
  | cons b w ih =>
    change jumps false true (a :: b :: w) + _ = jumps true false (a :: b :: w) + _
    rw [jumps_cons, jumps_cons]
    rw [List.getLastD_cons]
    specialize ih b
    cases a <;> cases b <;> simp [jumps] at * <;> omega

/-- **Balanced adjacent transitions.** This language tests equality between the number of
zero-to-one changes and the number of one-to-zero changes. Words shorter than two letters
satisfy the test because they have no adjacent pair.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 3, Exercises 1(l) and
4(y), pp. 21 and 23 (PDF pp. 56 and 58),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercises ask for a DFA and a regularity classification for equal counts of the two binary
transitions. The list-based language, including words with no transitions, is defined here. -/
def balancedTransitions : Language Bool :=
  {w | (occurrences [false, true] w).length = (occurrences [true, false] w).length}

private theorem mem_cons (a : Bool) (w : List Bool) :
    a :: w ∈ balancedTransitions ↔ w.getLastD a = a := by
  change jumps false true _ = jumps true false _ ↔ _
  have h := binary_transition_counts a w
  generalize w.getLastD a = c at h ⊢
  cases a <;> cases c <;> simp [jumps] at * <;> omega

private def endState (a b : Bool) : Option (Bool × Bool) := some (a, b)

private def endpoints : DFA Bool (Option (Bool × Bool)) where
  start := none
  step q b := some (q.elim b Prod.fst, b)
  accept := {q | q.elim true (fun p => p.1 == p.2) = true}

private theorem run_end (a b : Bool) (w : List Bool) :
    endpoints.evalFrom (endState a b) w = endState a (w.getLastD b) := by
  induction w generalizing b with
  | nil => rfl
  | cons c w ih => rw [List.getLastD_cons]; exact ih c

private theorem accepts_end : endpoints.accepts = balancedTransitions := by
  ext w
  cases w with
  | nil => exact iff_of_true rfl rfl
  | cons a w =>
    rw [mem_cons, DFA.mem_accepts]
    change endpoints.evalFrom (endState a a) w ∈ endpoints.accept ↔ _
    rw [run_end]
    change (a == w.getLastD a) = true ↔ w.getLastD a = a
    rw [beq_iff_eq, eq_comm]

private def prefixWitness : Option (Bool × Bool) → List Bool
  | none => []
  | some (a, b) => [a, b]

/-- **Five states are necessary and sufficient.** Among complete DFAs for the binary language
with equally many upward and downward changes, the minimum state count is five.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 3, Exercise 1(l), p. 21,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>, which asks for a
recognizer; the sharp lower bound is proved here. -/
theorem balancedTransitions_state_count :
    (∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q), D.accepts = balancedTransitions ∧
      Fintype.card Q = 5) ∧
    ∀ {Q : Type} [Fintype Q] (D : DFA Bool Q), D.accepts = balancedTransitions →
      5 ≤ Fintype.card Q := by
  refine ⟨⟨_, inferInstance, endpoints, accepts_end, by decide⟩, ?_⟩
  intro Q _ D hD
  let test (p : Option (Bool × Bool)) (x : List Bool) :=
    (endpoints.eval (prefixWitness p ++ x)).elim true (fun q => q.1 == q.2)
  have separated : ∀ p q : Option (Bool × Bool),
      (test p [] = test q [] ∧ test p [false] = test q [false] ∧ test p [true] = test q [true]) →
        p = q := by decide
  have inj : Function.Injective (fun p => D.eval (prefixWitness p)) := by
    intro p q he
    have eqTest (x : List Bool) : test p x = test q x := by
      apply Bool.eq_iff_iff.mpr
      change prefixWitness p ++ x ∈ endpoints.accepts ↔ prefixWitness q ++ x ∈ endpoints.accepts
      rw [accepts_end, ← hD, DFA.mem_accepts, DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append,
        DFA.evalFrom_of_append]
      exact Iff.of_eq (congrArg (fun z => D.evalFrom z x ∈ D.accept) he)
    exact separated p q ⟨eqTest [], eqTest [false], eqTest [true]⟩
  exact (show Fintype.card (Option (Bool × Bool)) = 5 by decide) ▸
    Fintype.card_le_of_injective _ inj

end Cslib.Language
