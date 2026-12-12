/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Feasible locations of one distinguished pattern occurrence -/

@[expose] public section
namespace AnchoredEmbedding

/-- **Compute how much of the text a greedy prefix embedding consumes.**
A zero result embeds the empty pattern. If the next text letter agrees, use it; otherwise
skip it and charge one position. Failure means even the complete text does not suffice.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§2.10, definition of subsequence, p. 77,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This uses the
textbook deletion-order definition of subsequences. -/
def needed {A : Type*} [DecidableEq A] : List A → List A → Option Nat
  | [],_ => some 0 | _::_,[] => none
  | a::s,b::t => if a=b then (needed s t).map (·+1) else (needed (a::s) t).map (·+1)

/-- **Return precisely the positions that can realize the marked pattern letter.**
Compute the minimum space for the left and reversed right pieces. A position must leave
that much text on both sides and must hold the distinguished letter. Other occurrences
of the same letter in the pattern do not stand for the marked occurrence.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§2.10, definition of subsequence, p. 77,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The two-sided
position window refines simple subsequence membership. -/
def positions {A : Type*} [DecidableEq A] (u : List A) (a : A) (v t : List A) :=
  match needed u t, needed v.reverse t.reverse with
  | some l,some r => (List.range t.length).filter
      (fun i => decide (l ≤ i ∧ t[i]? = some a ∧ i+r < t.length))
  | _,_ => []

/-- **An index survives exactly when the prefix and suffix embeddings can meet at that index.**
All matching positions in the computed interval work independently of the chosen greedy
witnesses. The ordered result has no duplicates, so a singleton certifies that every
embedding uses this same text coordinate for the marked occurrence.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§2.10, definition of subsequence, p. 77,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The source defines
embedding by deletion. The greedy threshold, reversed-tail test and exact coordinate set are
derived here for a prescribed split of the pattern. -/
theorem window {A : Type*} [DecidableEq A] (u : List A) (a : A) (v t : List A) :
    (positions u a v t).Nodup ∧ ∀ i, i ∈ positions u a v t ↔
      t[i]?=some a ∧ u.Sublist (t.take i) ∧ v.Sublist (t.drop (i+1)) := by
  have greedy (s w : List A) (k : Nat) (lim : k≤w.length) :
      s.Sublist (w.take k) ↔ ∃ n≤k, needed s w=some n := by
    induction w generalizing s k with
    | nil => have e : k=0 := by simpa using lim
             cases s <;> simp [needed,e]
    | cons b w ih => cases s with
      | nil => simp [needed]
      | cons c s => cases k with
        | zero => by_cases eq : c=b <;> simp [needed,eq]
        | succ k =>
          have le : k≤w.length := by simpa using lim
          by_cases eq : c=b
          · subst b; simp [needed,ih s k le]
          · rw [List.take_succ_cons,List.cons_sublist_cons']; simp [needed,eq,ih (c::s) k le]
  have bound (i : Nat) (h : t[i]?=some a) : i<t.length := by
    by_contra! ge; simp [List.getElem?_eq_none ge] at h
  constructor
  · unfold positions; split <;> first | exact List.Nodup.filter _ List.nodup_range | simp
  · intro i; by_cases letter : t[i]?=some a
    · have lt := bound i letter
      have eq : (t.drop (i+1)).reverse=t.reverse.take (t.length-(i+1)) := by
        simp [List.reverse_drop]
      have right : v.Sublist (t.drop (i+1)) ↔
          v.reverse.Sublist (t.reverse.take (t.length-(i+1))) := by
        rw [←eq,List.reverse_sublist]
      rw [right,greedy u t i (by omega),greedy v.reverse t.reverse _ (by simp)]
      cases l : needed u t <;> cases r : needed v.reverse t.reverse <;>
        simp only [positions,l,r,List.mem_filter,List.mem_range,decide_eq_true_eq,letter,lt,
          true_and,reduceCtorEq,Option.some.injEq,List.not_mem_nil] <;> grind
    · cases l : needed u t <;> cases r : needed v.reverse t.reverse <;> simp [positions,l,r,letter]

end AnchoredEmbedding
