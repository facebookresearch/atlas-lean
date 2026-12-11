/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.EpsilonNFA
import Mathlib.Tactic

/-! # One final state and a terminal silent step -/

@[expose] public section

namespace SingleExit

/-- **One fresh accepting exit for a deterministic automaton.**
Keep the original start state and every labeled transition. At an original accepting state
one may also take a silent edge to the fresh state. Only that state accepts, and it has no
outgoing edges. No nonemptiness requirement on the original language is necessary.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 2.18(1), p. 86,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The exercise asks for
one final state; this particular construction is given here. -/
def machine {A Q : Type*} (M : DFA A Q) : εNFA A (Option Q) where
  start := {some M.start}
  accept := {none}
  step s a := match s,a with
    | some q,some x => {some (M.step q x)}
    | some q,none => {t | t = none ∧ q ∈ M.accept}
    | none,_ => ∅

private theorem exits {A Q : Type*} (M : DFA A Q) (q : Q) (xs : List (Option A)) :
    (machine M).IsPath (some q) none xs ↔
      ∃ w, xs = w.map some ++ [none] ∧ M.evalFrom q w ∈ M.accept := by
  induction xs generalizing q with
  | nil => simp
  | cons a xs ih =>
    constructor
    · intro h; cases h with
      | cons t _ _ _ _ step tail =>
        cases a with
        | none =>
          obtain ⟨rfl,hq⟩ := step
          cases tail with
          | nil => exact ⟨[],rfl,hq⟩
          | cons _ _ _ _ _ bad _ => exact False.elim bad
        | some x =>
          change t = some (M.step q x) at step; subst t
          obtain ⟨w,rfl,ok⟩ := (ih _).1 tail; exact ⟨x::w,rfl,ok⟩
    · rintro ⟨w,e,ok⟩; cases w with
      | nil => obtain ⟨rfl,rfl⟩ := List.cons.inj e
               exact (εNFA.isPath_singleton (machine M)).2 ⟨rfl,ok⟩
      | cons x w =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj e
        exact .cons _ _ _ _ _ rfl ((ih (M.step q x)).2 ⟨w,rfl,ok⟩)

private theorem consume {A : Type*} (w : List A) : (w.map some ++ [none]).reduceOption = w := by
  induction w with
  | nil => rfl
  | cons a w ih => change a :: _ = a :: _; exact congrArg (a :: ·) ih

/-- **The final silent edge is the only extra step in any accepting path.**
From an original state $q$, a raw transition-label list reaches the sole final state exactly
when it is an ordinary accepted word from $q$, tagged as real letters and followed by a
single silent label. In particular the accepted language from the initial state is unchanged.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 2.18(1), p. 86,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The path
characterization proves the requested single-final-state recognition. -/
theorem characterization {A Q : Type*} (M : DFA A Q) : (machine M).accepts = M.accepts ∧
    ∀ q xs, (machine M).IsPath (some q) none xs ↔
      ∃ w, xs = w.map some ++ [none] ∧ M.evalFrom q w ∈ M.accept := by
  refine ⟨?_,exits M⟩
  ext w; rw [εNFA.mem_accepts_iff_exists_path]
  constructor
  · rintro ⟨s,t,l,hs,ht,h,hp⟩; change s = some M.start at hs; change t = none at ht; subst s t
    obtain ⟨v,rfl,ok⟩ := (exits _ _ _).1 hp
    rw [consume] at h; subst w; exact ok
  · intro ok; exact ⟨some M.start,none,w.map some ++ [none],rfl,rfl,consume w,
      (exits _ _ _).2 ⟨w,rfl,ok⟩⟩

end SingleExit
