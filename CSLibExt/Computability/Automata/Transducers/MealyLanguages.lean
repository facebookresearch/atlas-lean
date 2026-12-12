/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Transducers.Sequential
import Mathlib.Basic.Finite.Prod
import Mathlib.Computability.NFA

/-!
# Output and fixed-word languages of Mealy machines

The words are finite lists, and `MealyMachine.transduce` always runs the machine from
its designated start state. Only the state type needs to be finite.
-/

public section

namespace Cslib.Automata.MealyMachine

variable {Q A B : Type*}

/-- **Regular output range of a Mealy machine.**
The output language of a finite-state Mealy machine is regular: it consists of all
words produced from the start state on some input word. The alphabets may differ.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, compilation of 28 December 2018,
Lecture 4, Exercise 5(a), pp. 17–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks for
regularity of the output range with finite alphabets. Here the proof needs only finitely many
states. -/
theorem isRegular_range_transduce [Finite Q] (M : MealyMachine Q A B) :
    Language.IsRegular (Set.range M.transduce) := by
  classical
  let _ := Fintype.ofFinite Q
  -- Read the output labels; each transition guesses an input letter producing that label.
  let N : NFA B Q :=
    { start := {M.start}, accept := Set.univ,
      step := fun q b => {r | ∃ a, (M.step q a).2 = b ∧ (M.step q a).1 = r} }
  have runs (ys : List B) (S : Set Q) :
      ys ∈ N.acceptsFrom S ↔ ∃ q ∈ S, ∃ xs, M.runOut q xs = ys := by
    induction ys generalizing S with
    | nil =>
      rw [N.nil_mem_acceptsFrom]
      exact ⟨fun ⟨q, hq, _⟩ => ⟨q, hq, [], rfl⟩, fun ⟨q, hq, _⟩ => ⟨q, hq, trivial⟩⟩
    | cons b ys ih =>
      rw [N.cons_mem_acceptsFrom, ih]
      constructor
      · rintro ⟨r, hr, xs, hxs⟩
        obtain ⟨q, hq, a, hb, rfl⟩ := NFA.mem_stepSet.mp hr
        exact ⟨q, hq, a :: xs, by rw [runOut_cons, hb, hxs]⟩
      · rintro ⟨q, hq, xs, hxs⟩
        cases xs with
        | nil => cases hxs
        | cons a xs =>
          obtain ⟨hb, ht⟩ := List.cons.inj ((runOut_cons M q a xs).symm.trans hxs)
          exact ⟨(M.step q a).1, NFA.mem_stepSet.mpr ⟨q, hq, a, hb, rfl⟩, xs, ht⟩
  refine Language.isRegular_iff.mpr ⟨Set Q, inferInstance, N.toDFA, ?_⟩
  rw [NFA.toDFA_correct, N.accepts_eq_acceptsFrom_start]
  ext ys
  change ys ∈ N.acceptsFrom {M.start} ↔ ∃ xs, M.runOut M.start xs = ys
  simp [runs]

/-- **Regularity of fixed words.**
For a finite-state Mealy machine with the same input and output alphabet, the words
that the machine maps to themselves form a regular language.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, compilation of 28 December 2018,
Lecture 4, Exercise 5(b), pp. 17–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks for
regularity of the fixed-word language with finite alphabets. Here the proof needs only finitely
many states. -/
theorem isRegular_fixedWords [Finite Q] (M : MealyMachine Q A A) :
    Language.IsRegular {w | M.transduce w = w} := by
  classical
  let _ := Fintype.ofFinite Q
  -- The flag stays false after the first mismatching letter.
  let D : DFA A (Q × Bool) :=
    { start := (M.start, true), accept := {p | p.2 = true},
      step := fun (q, ok) a => ((M.step q a).1, ok && decide ((M.step q a).2 = a)) }
  have flag_iff (xs : List A) (q : Q) (ok : Bool) :
      (D.evalFrom (q, ok) xs).2 = true ↔ ok = true ∧ M.runOut q xs = xs := by
    induction xs generalizing q ok with
    | nil => simp [runOut, runFrom]
    | cons a xs ih =>
      rw [DFA.evalFrom_cons, runOut_cons]
      change (D.evalFrom ((M.step q a).1, ok && decide ((M.step q a).2 = a)) xs).2 = true ↔ _
      rw [ih]
      simp [and_assoc]
  refine Language.isRegular_iff.mpr ⟨Q × Bool, inferInstance, D, ?_⟩
  ext w
  change (D.evalFrom (M.start, true) w).2 = true ↔ M.runOut M.start w = w
  simp [flag_iff]

/-- **Regularity of words fixed after two passes.**
For a finite-state Mealy machine with the same input and output alphabet, the words
mapped to themselves by two successive applications of its word function form a regular
language. Each application starts in the designated start state.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, compilation of 28 December 2018,
Lecture 4, Exercise 5(c), pp. 17–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks for
regularity of the words fixed after two passes from the designated start with finite alphabets.
Here the proof needs only finitely many states. -/
theorem isRegular_fixedWords_secondIterate [Finite Q] (M : MealyMachine Q A A) :
    Language.IsRegular {w | M.transduce (M.transduce w) = w} := by
  let C : MealyMachine (Q × Q) A A :=
    { start := (M.start, M.start), step := fun (p, q) a =>
        let (p', b) := M.step p a
        let (q', c) := M.step q b
        ((p', q'), c) }
  have cascade (w : List A) (p q : Q) : C.runOut (p, q) w = M.runOut q (M.runOut p w) := by
    induction w generalizing p q with
    | nil => rfl
    | cons a w ih =>
      simp only [runOut_cons]
      exact congrArg (List.cons _) (ih _ _)
  have h (w : List A) : C.transduce w = M.transduce (M.transduce w) := cascade w M.start M.start
  simpa only [h] using C.isRegular_fixedWords

end Cslib.Automata.MealyMachine
