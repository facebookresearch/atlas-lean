/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.CommonPalindrome.Alignment

/-!
# Matching centers and equal-letter outer pairs

Generate the matched occurrence grid once. Keep only increasing pairs whose two matches
carry the same symbol; each such pair defines a potential shell, with four original
positions. Open shells exclude all four boundary coordinates when searching for a center.
-/

@[expose] public section
namespace Cslib.Algorithms.Lean.CommonPalindrome
open List
variable {α : Type*} [DecidableEq α]

/-- **Enumerate every pair of equal occurrences.** Different alignments of repeated
letters are distinct grid points; the two input lengths can be different.

Source: matching grid of Chowdhury et al., *Computing a Longest Common Palindromic
Subsequence*, §4.1, p. 6, https://arxiv.org/abs/1110.5296v1. -/
def matchGrid (x y : List α) : List (Pos x.length y.length) :=
  ((finRange x.length) ×ˢ (finRange y.length)).filter (fun p => x.get p.1 = y.get p.2)

/-- **The matched grid is exhaustive.** It tests the actual two input readings, not a
hash of a symbol or an order on the alphabet.

Source: direct correctness of match enumeration here. -/
theorem mem_matches (x y : List α) (p : Pos x.length y.length) :
    p ∈ matchGrid x y ↔ x.get p.1 = y.get p.2 := by cases p; simp [matchGrid]

/-- **Candidate four-endpoint shells from supplied position pairs.** Test strict advance on
both axes and equality of the two letters in the first word. With `matchGrid x y` as input,
all four letters agree. This function has no second word and cannot validate raw pairs.

Source: equal-symbol match pairs in Chowdhury et al., §4.1, p. 6. -/
def shells (x : List α) {m} (ps : List (Pos x.length m)) :=
  (ps ×ˢ ps).filter (fun (p,q) => Before p q ∧ x.get p.1 = x.get q.1)

/-- **Membership in the supplied shell list.** Both corners must occur in the input list,
increase on both axes and carry equal letters in the first word. They are matches in both
words when the input list comes from `matchGrid`.

Source: matched-shell construction here. -/
theorem mem_shells (x : List α) {m} (ps : List (Pos x.length m)) (p q) : (p,q) ∈ shells x ps ↔
    p ∈ ps ∧ q ∈ ps ∧ Before p q ∧ x.get p.1 = x.get q.1 := by simp [shells,and_assoc]

/-- **Width ranking for shell subproblems**, using the distance between their two
positions in the first word. Both words constrain nesting, although one suffices to
order the evaluation.

Source: topological rank for the nested-shell table here. -/
def width {n m} (s : Pos n m × Pos n m) := s.2.1.val - s.1.1.val

/-- **Proper nesting strictly decreases the stored width.** Both endpoints of the inner
shell must be in the strict interior of the outer one. There is no edge between states
of equal rank, even in words with repeated letters.

Source: coordinate inequalities for the shell recurrence here. -/
theorem width_lt {n m} {s t : Pos n m × Pos n m} (left : Inside (some s) t.1)
    (right : Inside (some s) t.2) (ordered : Before t.1 t.2) : width t < width s := by
  have h₁ : s.1.1.val < t.1.1.val := left.1.1
  have h₂ : t.2.1.val < s.2.1.val := right.2.1
  have h₃ : t.1.1.val < t.2.1.val := ordered.1
  unfold width; omega

/-- **Number of candidate states is bounded by the square of the number of matches.**
For a raw input list the bound uses its length, counting repetitions. It does not bound
transition costs or
the complexity of a geometric range-search data structure.

Source: list product bound for the match-pair implementation here. -/
theorem length_shells_le (x : List α) {m} (ps : List (Pos x.length m)) :
    (shells x ps).length ≤ ps.length ^ 2 := by
  unfold shells; apply (List.length_filter_le ..).trans; simp [List.length_product,Nat.pow_succ]

end Cslib.Algorithms.Lean.CommonPalindrome
