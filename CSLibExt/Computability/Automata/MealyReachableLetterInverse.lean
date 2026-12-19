/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Transducers.Sequential
import Mathlib.Tactic

/-! # Recovering the input to a synchronous Mealy transducer -/

@[expose] public section
namespace MealyUndo

/-- **Run a letter-output machine on an input word, returning its output and ending state.**
There is one output for each input, emitted before processing the rest of the word. No
hypothesis on reachable or unreachable states is needed for this reference function.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
Mealy-machine exercise, pp. 17–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. These are the
recursive Mealy output and transition semantics of the exercise. -/
def emit {Q A B : Type*} (next : Q → A → Q) (out : Q → A → B) (q : Q) : List A → List B × Q
  | [] => ([],q)
  | a::w => let (s,t) := emit next out (next q a) w; (out q a::s,t)

/-- **Read the output by choosing the first input letter with the prescribed emission.**
If no input produces the next output, reject. The decoder steps in the original machine
using the selected letter; it never needs to look ahead. Repeated dictionary entries
are harmless when the local output map is injective.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
Mealy-machine exercise, pp. 17–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This is a partial
inverse built from the source's letter-output semantics. -/
def decode {Q A B : Type*} [DecidableEq B] (letters : List A) (next : Q → A → Q)
    (out : Q → A → B) (q : Q) : List B → Option (List A)
  | [] => some []
  | b::s => (letters.find? (fun a => out q a==b)).bind (fun a =>
      (decode letters next out (next q a) s).map (a::·))

/-- **Global injectivity of the output is equivalent to single-step recoverability.**
The condition is tested only after prefixes starting in the designated initial state.
If two input letters collide there, ending just after that letter gives different inputs
with identical outputs. Conversely the first matching letter is then forced, establishing
both left inversion and rejection of exactly the strings outside the output image.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
Mealy-machine exercise, pp. 17–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes the output word of a Mealy machine. The reachable-state criterion and exact partial
decoder are derived here for exhaustive input dictionaries. -/
theorem inverse {Q A B : Type*} [DecidableEq B] (letters : List A) (allA : ∀ a, a ∈ letters)
    (next : Q → A → Q) (out : Q → A → B) (start : Q) :
    let E := emit next out
    let D := decode letters next out
    let localOk := ∀ p : List A, Function.Injective (out (E start p).2)
    (Function.Injective (fun w => (E start w).1) ↔ localOk) ∧
      (localOk → ∀ y w, D start y=some w ↔ (E start w).1=y) := by
  intro E D ok
  have cat (p s : List A) (q : Q) :
      E q (p++s)=((E q p).1++(E (E q p).2 s).1,(E (E q p).2 s).2) := by
    induction p generalizing q with | nil => rfl | cons a p ih => simp [E,emit,ih] at *
  have sound (q : Q) (y : List B) (w : List A) : D q y=some w → (E q w).1=y := by
    induction y generalizing q w with
    | nil => intro m; have e : ([] : List A)=w := Option.some.inj m; subst w; rfl
    | cons b y ih =>
      cases e : letters.find? (fun a => out q a==b) with
      | none => simp [D,decode,e]
      | some a => simp only [D,decode,e,Option.bind_some,Option.map_eq_some_iff]; rintro ⟨u,d,rfl⟩
                  have o := List.find?_some e; simp [E,emit,ih _ _ d,beq_iff_eq.mp o]
  have left (h : ok) (p w : List A) : D (E start p).2 (E (E start p).2 w).1=some w := by
    induction w generalizing p with
    | nil => rfl
    | cons a w ih =>
      let q := (E start p).2
      have hit : letters.find? (fun x => out q x==out q a)=some a := by
        cases e : letters.find? (fun x => out q x==out q a) with
        | none => have no := List.find?_eq_none.mp e a (allA a); simp at no
        | some v => exact congrArg some ((h p) (by simpa using List.find?_some e))
      have sub := ih (p++[a]); rw [cat] at sub
      change (letters.find? _).bind _=some _; rw [hit]; simpa [E,emit,D,q] using sub
  constructor
  · constructor
    · intro h p a b eq
      have tails : (E start (p++[a])).1=(E start (p++[b])).1 := by
        rw [cat,cat]; simp [E,emit,eq]
      have := h tails; simpa using this
    · intro h u v eq; have lu := left h [] u; have lv := left h [] v
      change D start (E start u).1=some u at lu; change D start (E start v).1=some v at lv
      change (E start u).1=(E start v).1 at eq
      rw [eq,lv] at lu; exact (Option.some.inj lu).symm
  · intro h y w; refine ⟨sound start y w,?_⟩; rintro rfl; exact left h [] w

/-- **For a Mealy machine the test concerns precisely the states reached from its own start.**
The input dictionary must include every letter, while states and outputs need not form
finite types. Equal emissions of different letters at an unreachable state impose no
restriction on injectivity of the transduction.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
Mealy-machine exercise, pp. 17–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This specializes
the criterion to the repository's synchronous Mealy semantics. -/
theorem nativeCriterion {Q A B : Type*} (M : Cslib.Automata.MealyMachine Q A B)
    (letters : List A) (allA : ∀ a, a ∈ letters) :
    Function.Injective M.transduce ↔ ∀ p : List A,
      Function.Injective (fun a => (M.step (M.runState M.start p) a).2) := by
  classical
  let next := fun q a => (M.step q a).1; let out := fun q a => (M.step q a).2
  have agree (q : Q) (w : List A) : emit next out q w=(M.runOut q w,M.runState q w) := by
    induction w generalizing q with
    | nil => rfl
    | cons a w ih => simp [emit,next,out,ih,Cslib.Automata.MealyMachine.runOut_cons,
        Cslib.Automata.MealyMachine.runState_cons]
  change Function.Injective (fun w => M.runOut M.start w) ↔ _
  simpa only [agree,out] using
    (inverse letters allA next out M.start).1

end MealyUndo
