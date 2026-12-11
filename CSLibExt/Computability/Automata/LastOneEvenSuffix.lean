/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.Card

/-! # A reset-and-toggle detector for the final zero run -/

@[expose] public section

namespace LastOneParity

/-- **Three-state detector for the zero run following the last one.**
Use a fresh state before any one has appeared. The two remaining states record whether the
number of trailing zeros is even (true) or odd (false). A one resets every state to even; a
zero swaps the parity states but leaves the fresh state fixed. Only the even state accepts.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.2, pp. 23–25, gives the diagram, its full three-row table, and the language.
The two parity states are encoded as tagged Booleans to distinguish them from the fresh state. -/
def machine : DFA Bool (Option Bool) where
  start := none
  step q b := if b then some true else q.map Bool.not
  accept := {some true}

private theorem zeros (q : Option Bool) (k : ℕ) :
    machine.evalFrom q (List.replicate k false) = if k%2 = 0 then q else q.map Bool.not := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, DFA.evalFrom_cons, ih]
    have h₀ : machine.step q false = q.map Bool.not := rfl
    rw [h₀]
    by_cases h : k%2 = 0
    · have h' : (k+1)%2 ≠ 0 := by omega
      simp [h,h']
    · have h' : (k+1)%2 = 0 := by omega
      cases q <;> simp [h,h']

private theorem reset (q : Option Bool) (p : List Bool) (k : ℕ) :
    machine.evalFrom q (p ++ true :: List.replicate k false) = some (decide (k%2 = 0)) := by
  rw [DFA.evalFrom_of_append,DFA.evalFrom_cons,zeros]
  change (if k%2 = 0 then some true else some false) = _
  split_ifs <;> simp_all

private theorem split_word (w : List Bool) : (∃ k, w = List.replicate k false) ∨
    ∃ p k, w = p ++ true :: List.replicate k false := by
  induction w using List.reverseRecOn with
  | nil => exact Or.inl ⟨0,rfl⟩
  | append_singleton w b ih =>
    cases b with
    | true => exact Or.inr ⟨w,0,rfl⟩
    | false =>
      rcases ih with ⟨k,rfl⟩ | ⟨p,k,rfl⟩
      · exact Or.inl ⟨k+1,(List.replicate_succ').symm⟩
      · exact Or.inr ⟨p,k+1,by rw [List.replicate_succ']; simp⟩

/-- **Acceptance means the rightmost one has an even zero suffix.**
A finite bit string is accepted precisely when some prefix is followed by one and then exactly
$2k$ zeros for some natural $k$. The empty prefix and $k=0$ are allowed. Neither the empty word
nor an all-zero word qualifies, even one with an even total length.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.2, pp. 23–25, explicitly displays the language of the three-state table.
Here the final occurrence is identified by a decomposition of the input word. -/
theorem accepts_iff (w : List Bool) : w ∈ machine.accepts ↔
    ∃ p : List Bool, ∃ k : ℕ, w = p ++ true :: List.replicate (2*k) false := by
  change machine.evalFrom none w = some true ↔ _
  constructor
  · intro hw
    rcases split_word w with ⟨k,rfl⟩ | ⟨p,k,rfl⟩
    · rw [zeros] at hw
      split at hw <;> contradiction
    · rw [reset] at hw
      have hh : k%2 = 0 := by simpa using hw
      exact ⟨p,k/2,by rw [show 2*(k/2) = k by omega]⟩
  · rintro ⟨p,k,rfl⟩
    simp [reset]

/-- **There are exactly four actions of words on the three states.**
Each input induces one of four state transformations: identity, toggle the previous parity,
constant even, or constant odd. All are attained, by the empty word, zero, one and one-zero,
respectively. This describes action from any state, not only acceptance from the start.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.2, pp. 23–25, supplies the letter transitions and accepted words. The exact
classification of the transformations induced by arbitrary input words is derived here. -/
theorem word_actions (F : Option Bool → Option Bool) :
    (∃ w, F = fun q => machine.evalFrom q w) ↔ F = id ∨ F = Option.map Bool.not ∨
      F = (fun _ => some true) ∨ F = (fun _ => some false) := by
  constructor
  · rintro ⟨w,rfl⟩
    rcases split_word w with ⟨k,rfl⟩ | ⟨p,k,rfl⟩
    · by_cases h : k%2 = 0
      · exact Or.inl (funext fun q => by simp [zeros,h])
      · exact Or.inr (Or.inl (funext fun q => by simp [zeros,h]))
    · by_cases h : k%2 = 0
      · exact Or.inr (Or.inr (Or.inl (funext fun q => by simp [reset,h])))
      · exact Or.inr (Or.inr (Or.inr (funext fun q => by simp [reset,h])))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨[],rfl⟩
    · exact ⟨[false],rfl⟩
    · exact ⟨[true],rfl⟩
    · exact ⟨[true,false],rfl⟩

end LastOneParity
