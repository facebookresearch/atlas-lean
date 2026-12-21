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

open Cslib.Automata

/-- **Read the output by choosing the first input letter with the prescribed emission.**
If no input produces the next output, reject. The decoder steps in the original machine
using the selected letter; it never needs to look ahead. Repeated dictionary entries
are harmless when the local output map is injective.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
Mealy-machine exercise, pp. 17–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This is a partial
inverse built from the source's letter-output semantics. -/
def decode {Q A B : Type*} [DecidableEq B] (letters : List A) (M : MealyMachine Q A B) (q : Q) :
    List B → Option (List A)
  | [] => some []
  | b::s => (letters.find? (fun a => (M.step q a).2==b)).bind (fun a =>
      (decode letters M (M.step q a).1 s).map (a::·))

/-- **Global injectivity of the output is equivalent to single-step recoverability.**
The condition is tested only after prefixes starting in the designated initial state.
If two input letters collide there, ending just after that letter gives different inputs
with identical outputs. Conversely the first matching letter is then forced, establishing
both left inversion and rejection of exactly the strings outside the output image. The input
dictionary must include every letter, while states and outputs need not form finite types.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
Mealy-machine exercise, pp. 17–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes the output word of a Mealy machine. The reachable-state criterion and exact partial
decoder are derived here for exhaustive input dictionaries. -/
theorem inverse {Q A B : Type*} [DecidableEq B] (letters : List A) (allA : ∀ a, a ∈ letters)
    (M : MealyMachine Q A B) :
    let localOk := ∀ p : List A,
      Function.Injective (fun a => (M.step (M.runState M.start p) a).2)
    (Function.Injective M.transduce ↔ localOk) ∧
      (localOk → ∀ y w, decode letters M M.start y = some w ↔ M.transduce w = y) := by
  intro ok
  have catO (p s : List A) (q : Q) :
      M.runOut q (p ++ s) = M.runOut q p ++ M.runOut (M.runState q p) s := by
    induction p generalizing q with
    | nil => rfl
    | cons a p ih => simp [MealyMachine.runOut_cons, MealyMachine.runState_cons, ih]
  have catS (p s : List A) (q : Q) : M.runState q (p ++ s) = M.runState (M.runState q p) s := by
    induction p generalizing q with
    | nil => rfl
    | cons a p ih => simp [MealyMachine.runState_cons, ih]
  have sound (q : Q) (y : List B) (w : List A) :
      decode letters M q y = some w → M.runOut q w = y := by
    induction y generalizing q w with
    | nil => intro m; have e : ([] : List A) = w := Option.some.inj m; subst w; rfl
    | cons b y ih =>
      cases e : letters.find? (fun a => (M.step q a).2 == b) with
      | none => simp [decode, e]
      | some a =>
        simp only [decode, e, Option.bind_some, Option.map_eq_some_iff]; rintro ⟨u, d, rfl⟩
        have o := List.find?_some e
        rw [MealyMachine.runOut_cons, ih _ _ d, beq_iff_eq.mp o]
  have left (h : ok) (p w : List A) :
      decode letters M (M.runState M.start p) (M.runOut (M.runState M.start p) w) = some w := by
    induction w generalizing p with
    | nil => rfl
    | cons a w ih =>
      let q := M.runState M.start p
      have hit : letters.find? (fun x => (M.step q x).2 == (M.step q a).2) = some a := by
        cases e : letters.find? (fun x => (M.step q x).2 == (M.step q a).2) with
        | none => have no := List.find?_eq_none.mp e a (allA a); simp at no
        | some v => exact congrArg some ((h p) (by simpa using List.find?_some e))
      have rs : M.runState q [a] = (M.step q a).1 := rfl
      have sub := ih (p ++ [a]); rw [catS] at sub
      change decode letters M q (M.runOut q (a :: w)) = some (a :: w)
      rw [MealyMachine.runOut_cons, decode, hit, Option.bind_some]
      change M.runState q [a] = _ at rs
      rw [rs] at sub; rw [sub]; rfl
  have ro (s : Q) (x : A) : M.runOut s [x] = [(M.step s x).2] := rfl
  constructor
  · constructor
    · intro hinj p a b eq
      have tails : M.transduce (p ++ [a]) = M.transduce (p ++ [b]) := by
        change M.runOut M.start (p ++ [a]) = M.runOut M.start (p ++ [b])
        rw [catO, catO, ro, ro]; simp only at eq; rw [eq]
      have := hinj tails; simpa using this
    · intro h u v eq
      have lu := left h [] u; have lv := left h [] v
      change decode letters M M.start (M.transduce u) = some u at lu
      change decode letters M M.start (M.transduce v) = some v at lv
      rw [eq, lv] at lu; exact (Option.some.inj lu).symm
  · intro h y w; refine ⟨sound M.start y w, ?_⟩; rintro rfl; exact left h [] w

end MealyUndo
