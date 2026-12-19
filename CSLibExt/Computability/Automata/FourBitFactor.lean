/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
import Mathlib.Tactic

/-! # A five-state automaton for a binary factor -/

@[expose] public section

namespace FourBitFactor

private def pat := [true,false,true,true]
private def pre (x y : List Bool) := x.isPrefixOf y
private def seen : List Bool → Bool
  | [] => false
  | b :: w => pre pat (b :: w) || seen w

private theorem decomp (w : List Bool) : seen w = true ↔ ∃ a b, w = a ++ pat ++ b := by
  induction w with
  | nil => simp [seen,pat]
  | cons x w ih =>
    rw [seen,Bool.or_eq_true,ih]
    constructor
    · rintro (p | ⟨a,b,e⟩)
      · obtain ⟨b,h⟩ := List.isPrefixOf_iff_prefix.mp p
        exact ⟨[],b,h.symm⟩
      · exact ⟨x :: a,b,by simp [e]⟩
    · rintro ⟨a,b,e⟩
      cases a with
      | nil => left; apply List.isPrefixOf_iff_prefix.mpr; exact ⟨b,e.symm⟩
      | cons y a => right; exact ⟨a,b,(List.cons.inj e).2⟩

/-- **Five-state streaming detector for the binary word 1011.**
States zero through three track a matching suffix of length zero through three. State four
records a completed occurrence and remains accepting. A mismatch can preserve a shorter
suffix; in particular, reading zero in state three returns to state two, not zero.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§2.7, displayed binary substring expression, p. 53,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The source gives the
substring language by an expression. This DFA is supplied here. -/
def machine : DFA Bool (Fin 5) where
  start := 0
  accept := {4}
  step q b := match q.val with
    | 0 => if b then 1 else 0
    | 1 => if b then 1 else 2
    | 2 => if b then 3 else 0
    | 3 => if b then 4 else 2
    | _ => 4

private def ready (q : Fin 5) (w : List Bool) : Bool := match q.val with
  | 0 => seen w
  | 1 => pre [false,true,true] w || seen w
  | 2 => pre [true,true] w || seen w
  | 3 => pre [true] w || pre [false,true,true] w || seen w
  | _ => true

private theorem step_ready (q : Fin 5) (b : Bool) (w : List Bool) :
    ready q (b :: w) = ready (machine.step q b) w := by
  fin_cases q <;> cases b <;>
    simp [ready,machine,seen,pre,pat,List.isPrefixOf]
  grind

private theorem replay (w : List Bool) (q : Fin 5) :
    machine.evalFrom q w = 4 ↔ ready q w = true := by
  induction w generalizing q with
  | nil => fin_cases q <;> decide
  | cons b w ih => rw [DFA.evalFrom_cons,ih,step_ready]

/-- **The streaming language is exactly the contiguous-factor language.**
A binary word is accepted precisely when it splits into an arbitrary prefix, 1011, and an
arbitrary suffix. The prefix or suffix may be empty and occurrences may overlap.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§2.7, displayed binary substring expression, p. 53,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This proves that the
transition table recognizes the displayed expression's language. -/
theorem accepts_iff (w : List Bool) : w ∈ machine.accepts ↔
    ∃ a b : List Bool, w = a ++ [true,false,true,true] ++ b := by
  change machine.evalFrom 0 w = 4 ↔ _
  exact (replay w 0).trans (decomp w)

/-- **Each state is reachable and has a distinct continuation language.**
The length-$i$ prefix of 1011 reaches state $i$. For any two different states, completing
the longer prefix reaches acceptance from its own state but not from the shorter one.
Thus the five rows describe five different right languages.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§2.7, displayed binary substring expression, p. 53,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. These
distinguishability certificates are proved here, not stated in the example. -/
theorem separates : (∀ i : Fin 5, machine.eval ([true,false,true,true].take i.val) = i) ∧
    ∀ i j : Fin 5, i < j → machine.evalFrom j ([true,false,true,true].drop j.val) = 4 ∧
      machine.evalFrom i ([true,false,true,true].drop j.val) ≠ 4 := by decide

end FourBitFactor
