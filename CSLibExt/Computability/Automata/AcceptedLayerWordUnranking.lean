/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
import Mathlib.Tactic

/-! # Exact random access to one accepted length layer -/

@[expose] public section
namespace WordUnrank

/-- **Count the accepting suffixes of length $n$ from the current state.**
At length zero the count is one or zero according to the state. At a positive length
partition by the first letter and add the two successor counts, even for equal successors.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§2.8.2, suffix-language equations (2.2)–(2.3), pp. 64–65,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This specializes the
state-language equations to the binary length layers. -/
def total {Q : Type*} (M : DFA Bool Q) [DecidablePred (· ∈ M.accept)] : Nat → Q → Nat
  | 0,q => if q ∈ M.accept then 1 else 0
  | n+1,q => total M n (M.step q false)+total M n (M.step q true)

/-- **Return the accepted word at a zero-based index, or none on an out-of-range index.**
At length zero, return the empty word if the state is accepting and the index is $0$, and
`none` otherwise. At length $n+1$ from state $q$, let $m$ be `total M n` at the false-successor
of $q$: if $i<m$, select index $i$ at length $n$ from the false-successor and prepend false;
otherwise select index $i-m$ at length $n$ from the true-successor and prepend true. So all
false-prefixed words precede the true-prefixed ones, and the selector skips the first block
once its count is known, without materialising its words.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§2.8.2, suffix-language equations (2.2)–(2.3), pp. 64–65,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This uses successor
counts to implement finite indexed enumeration. -/
def selectWord {Q : Type*} (M : DFA Bool Q) [DecidablePred (· ∈ M.accept)] :
    Nat → Q → Nat → Option (List Bool)
  | 0,q,i => if q ∈ M.accept ∧ i=0 then some [] else none
  | n+1,q,i => let m := total M n (M.step q false)
               if i<m then (selectWord M n (M.step q false) i).map (false::·)
               else (selectWord M n (M.step q true) (i-m)).map (true::·)

/-- **Assign a rank to an accepted suffix, rejecting words ending outside the final set.**
The length is determined by the supplied word. A true at its head contributes the number
of same-length completions beginning with false.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§2.8.2, suffix-language equations (2.2)–(2.3), pp. 64–65,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This computes the
inverse rank using the same continuation counts. -/
def rank {Q : Type*} (M : DFA Bool Q) [DecidablePred (· ∈ M.accept)] (q : Q) :
    List Bool → Option Nat
  | [] => if q ∈ M.accept then some 0 else none
  | a::w => (rank M (M.step q a) w).map ((if a then total M w.length (M.step q false) else 0)+·)

/-- **The accepted length layer is indexed without omissions, duplicates or gaps.**
The selector succeeds exactly below the computed total, and ranks precisely undo the
successful selections. A word admits a rank just when its DFA run is accepting. The
partition at each first bit puts the false block before the true block, including when
one of the blocks is empty.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§2.8.2, suffix-language equations (2.2)–(2.3), pp. 64–65,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The book describes
right languages and their equations. The gap-free indexing result and bounded selection
procedure are derived here. -/
theorem indexing {Q : Type*} (M : DFA Bool Q) [DecidablePred (· ∈ M.accept)] (n : Nat) (q : Q) :
    (∀ w, (rank M q w).isSome ↔ M.evalFrom q w ∈ M.accept) ∧
    (∀ i, (selectWord M n q i).isSome ↔ i<total M n q) ∧
    ∀ i w, selectWord M n q i=some w ↔ w.length=n ∧ rank M q w=some i := by
  have bound (s : Q) (w : List Bool) (i : Nat) (h : rank M s w=some i) : i<total M w.length s := by
    induction w generalizing s i with
    | nil => by_cases e : s ∈ M.accept <;> simp [rank,e] at h
             subst i; simp [total,e]
    | cons b w ih =>
      obtain ⟨j,hj,eq⟩ := Option.map_eq_some_iff.mp h
      have bd := ih _ _ hj
      cases b <;> simp [total] <;> simp at eq <;> omega
  constructor
  · intro w; induction w generalizing q with
    | nil => by_cases e : q ∈ M.accept <;> simp [rank,e]
    | cons a w ih => simpa [rank] using ih (M.step q a)
  induction n generalizing q with
  | zero => by_cases e : q ∈ M.accept <;> simp [selectWord,rank,total,e]; grind [rank]
  | succ n ih =>
    obtain ⟨lf,li⟩ := ih (M.step q false); obtain ⟨rf,ri⟩ := ih (M.step q true)
    constructor
    · intro i; by_cases h : i<total M n (M.step q false) <;>
        simp [selectWord,total,h,lf,rf] <;> omega
    · intro i w; by_cases h : i<total M n (M.step q false) <;> cases w with
      | nil => simp [selectWord,h]
      | cons b w => cases b <;> simp [selectWord,h,rank,li,ri] <;> grind

end WordUnrank
