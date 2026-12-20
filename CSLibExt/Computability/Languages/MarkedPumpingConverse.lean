/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
import Mathlib.Tactic

/-! # A nonregular language with a one-letter pumping decomposition -/

@[expose] public section

namespace MarkedPump

/-- **Three consecutive constant blocks.**
The three natural lengths count the markers, the middle letters and the final letters,
respectively. A zero length omits that block.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 2.30, pp. 89–90,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This constructor
represents the block words of the exercise. -/
def row (m n k : Nat) : List (Fin 3) :=
  List.replicate m 0 ++ List.replicate n 1 ++ List.replicate k 2

/-- **Ordered three-block words whose marker enables an equality test.**
The initial letter 0 marks the constrained branch. If at least one such marker occurs,
the subsequent blocks of 1s and 2s must have equal lengths. Without a marker these two
lengths are arbitrary; the empty word is a member.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 2.30, pp. 89–90,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The exercise
specifies the union; the digits here stand for its three letters. -/
def lang : Language (Fin 3) := {w | ∃ m n k, w = row m n k ∧ (m = 0 ∨ n = k)}

/-- **Every nonempty member can pump its first letter.**
Each nonempty word in the language has the form $bv$. Replacing the first letter by any
number of copies of itself, including zero, gives another member. Thus the prefix before
the repeated factor can always be empty and the pumping length is one.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 2.30, pp. 89–90,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The exercise requests
this pumping property. The case analysis is proved here. -/
theorem pump_first {w : List (Fin 3)} (h : w ∈ lang) (ne : w ≠ []) :
    ∃ b v, w = b :: v ∧ ∀ i, List.replicate i b ++ v ∈ lang := by
  obtain ⟨m,n,k,rfl,h⟩ := h
  cases m with
  | succ m =>
    refine ⟨0,row m n k,by simp [row,List.replicate_succ],fun i => ?_⟩
    exact ⟨i+m,n,k,
      by simp [row,-List.replicate_append_replicate,List.replicate_add,List.append_assoc],
      Or.inr (h.resolve_left (by omega))⟩
  | zero =>
    cases n with
    | succ n =>
      refine ⟨1,row 0 n k,by simp [row,List.replicate_succ],fun i => ?_⟩
      exact ⟨0,i+n,k,
        by simp [row,-List.replicate_append_replicate,List.replicate_add,List.append_assoc],
        Or.inl rfl⟩
    | zero =>
      cases k with
      | zero => exact (ne rfl).elim
      | succ k =>
        refine ⟨2,row 0 0 k,by simp [row,List.replicate_succ],fun i => ?_⟩
        exact ⟨0,0,i+k,by simp [row,-List.replicate_append_replicate,List.replicate_add],Or.inl rfl⟩

private theorem marker (i j : Nat) : row 1 i j ∈ lang ↔ i = j := by
  constructor
  · rintro ⟨m,n,k,h,h'⟩
    have h0 := congrArg (List.count (0 : Fin 3)) h
    have h1 := congrArg (List.count (1 : Fin 3)) h
    have h2 := congrArg (List.count (2 : Fin 3)) h
    simp [row,List.count_replicate] at h0 h1 h2
    omega
  · intro e; exact ⟨1,i,j,rfl,Or.inr e⟩

/-- **The marker language is not regular despite its pumping property.**
The language `lang` is not regular: no deterministic finite automaton accepts exactly it.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 2.30, pp. 89–90,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The exercise proposes
this distinguishing family and asks for nonregularity. -/
theorem not_regular : ¬lang.IsRegular := by
  -- After one marker and `i` copies of 1, the suffix of `i` copies of 2 is accepted, but the
  -- same suffix is rejected after a different number of 1s, so these prefixes reach
  -- pairwise distinct states of any recognizing automaton.
  rintro ⟨Q,_,M,hM⟩
  let lead (i : Nat) : List (Fin 3) := 0 :: List.replicate i 1
  have inj : Function.Injective (fun i => M.eval (lead i)) := by
    intro i j e
    have eq : M.evalFrom M.start (lead i ++ List.replicate i 2) =
        M.evalFrom M.start (lead j ++ List.replicate i 2) := by
      rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append ]
      exact congrArg (fun q => M.evalFrom q (List.replicate i 2)) e
    have acc : lead i ++ List.replicate i 2 ∈ M.accepts := by
      rw [hM]; exact (marker i i).2 rfl
    have acc' : lead j ++ List.replicate i 2 ∈ M.accepts := by
      change M.evalFrom M.start _ ∈ M.accept at acc ⊢; rwa [← eq]
    rw [hM] at acc'; exact ((marker j i).1 acc').symm
  let : Finite Nat := Finite.of_injective _ inj
  exact not_finite Nat

end MarkedPump
