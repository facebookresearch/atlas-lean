/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
import Mathlib.Tactic

/-! # Detect the first accepted prefix -/

@[expose] public section

namespace FirstAccept

/-- **Retain exactly those words with no shorter accepted prefix.**
The word itself must belong to the given language. Every split with at least one letter
remaining tests a proper prefix, including the empty prefix of a nonempty word.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 2.19, p. 87, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
This is the language in the exercise. -/
def minimal {A : Type*} (L : Language A) : Language A :=
  {w | w ∈ L ∧ ∀ p a s, w = p ++ a :: s → p ∉ L}

/-- **Monitor acceptance with one extra dead state.**
From an original state an input letter goes to the dead state if that state already accepts;
otherwise it follows the original transition. The currently visited original final states
still accept, so ending at the first one is permitted.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 2.19, p. 87, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The extra-state construction is supplied here. -/
def monitor {A Q : Type*} (M : DFA A Q) [DecidablePred (· ∈ M.accept)] : DFA A (Option Q) where
  start := some M.start
  accept := {s | ∃ q, s = some q ∧ q ∈ M.accept}
  step s a := s.bind fun q => if q ∈ M.accept then none else some (M.step q a)

private theorem dead {A Q : Type*} (M : DFA A Q) [DecidablePred (· ∈ M.accept)] (w : List A) :
    (monitor M).evalFrom none w = none := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

private theorem cons_split {A : Type*} (P : List A → Prop) (a : A) (w : List A) :
    (∀ p x s, a :: w = p ++ x :: s → P p) ↔ P [] ∧ ∀ p x s, w = p ++ x :: s → P (a :: p) := by
  constructor
  · intro h; exact ⟨h [] a w rfl,fun p x s e => h (a :: p) x s (congrArg (a :: ·) e)⟩
  · rintro ⟨h,k⟩ p x s e
    cases p with
    | nil => exact h
    | cons b p => obtain ⟨rfl,hw⟩ := List.cons.inj e; exact k p x s hw

private theorem fromState {A Q : Type*} (M : DFA A Q) [DecidablePred (· ∈ M.accept)] (w : List A)
    (q : Q) : (monitor M).evalFrom (some q) w ∈ (monitor M).accept ↔
    M.evalFrom q w ∈ M.accept ∧ ∀ p a s, w = p ++ a :: s → M.evalFrom q p ∉ M.accept := by
  induction w generalizing q with
  | nil => simp [monitor,DFA.evalFrom]
  | cons a w ih =>
    rw [cons_split,DFA.evalFrom_cons,DFA.evalFrom_cons]
    by_cases h : q ∈ M.accept
    · change (monitor M).evalFrom (if q ∈ M.accept then none else some (M.step q a)) w ∈ _ ↔ _
      rw [ite_eq_left_iff.mpr (fun hn => (hn h).elim), dead]; simp [monitor,h]
    · change (monitor M).evalFrom (if q ∈ M.accept then none else some (M.step q a)) w ∈ _ ↔ _
      simp only [h,↓reduceIte,ih,DFA.evalFrom_nil,DFA.evalFrom_cons,not_false_eq_true,true_and]

/-- **The monitor recognizes the prefix-minimal part of every regular language.**
For any deterministic automaton with decidable final-state membership, the monitored language
is the given language restricted to its prefix-minimal words. With finite original states,
the new state set is finite as well. If the initial state accepts, only the empty word passes.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 2.19, p. 87, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
Regularity is requested in the exercise; this equality proves it for the monitor. -/
theorem language {A Q : Type*} (M : DFA A Q) [DecidablePred (· ∈ M.accept)] :
    (monitor M).accepts = minimal M.accepts := by
  ext w; exact fromState M w M.start

/-- **Regularity is preserved by first acceptance.**
For any alphabet and regular language, removing the words that properly extend another
member leaves a regular language.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 2.19, p. 87, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
This is the claim posed in the exercise; its proof is given here. -/
theorem regular {A : Type*} {L : Language A} (h : L.IsRegular) : (minimal L).IsRegular := by
  classical
  obtain ⟨Q,_,M,rfl⟩ := h
  exact ⟨Option Q,inferInstance,monitor M,language M⟩

end FirstAccept
