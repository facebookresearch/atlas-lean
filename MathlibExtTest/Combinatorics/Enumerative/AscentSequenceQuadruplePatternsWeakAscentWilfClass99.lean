/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.List.Sublists
import Mathlib.Tactic.IntervalCases
import MathlibExt.Combinatorics.Enumerative.AscentSequenceQuadruplePatternsWeakAscentWilfClass99

/-!
# Tests for weak ascent Wilf equivalence, class 99

The length-four count is twelve. The words `0120` and `0102` distinguish the two families,
and words with repeated positive entries or repeated zeros after a positive entry are excluded.

Source: David Callan and Toufik Mansour, *Ascent Sequences and Weak Ascent Sequences
Avoiding a Quadruple of Length-3 Patterns*, INTEGERS 25 (2025), Article A80,
Theorem 5 (`integers-2025-A80-thm-5`).
-/

namespace
  MathlibExtTest.Combinatorics.Enumerative.AscentSequenceQuadruplePatternsWeakAscentWilfClass99

open MetaMathlibExt

private abbrev leftPatterns : Finset (List ℕ) :=
  {[0, 1, 1], [1, 0, 0], [1, 0, 2], [2, 0, 1]}

private abbrev rightPatterns : Finset (List ℕ) :=
  {[0, 1, 1], [1, 0, 0], [1, 2, 0], [2, 0, 1]}

private instance (w p : List ℕ) : Decidable (ContainsPattern w p) :=
  decidable_of_iff
    (∃ s ∈ w.sublistsLen p.length, ∀ i < p.length, ∀ j < p.length,
      (s.getD i 0 < s.getD j 0 ↔ p.getD i 0 < p.getD j 0))
    (by simp [ContainsPattern, List.mem_sublistsLen, and_assoc])

private def leftFour : Finset (List ℕ) :=
  {[0, 0, 0, 0], [0, 0, 0, 1], [0, 0, 0, 2], [0, 0, 0, 3],
    [0, 0, 1, 0], [0, 0, 1, 2], [0, 0, 1, 3], [0, 0, 2, 0],
    [0, 0, 2, 1], [0, 0, 2, 3], [0, 1, 2, 0], [0, 1, 2, 3]}

example : [0, 1, 2, 0] ∈ weakAscentAvoiders leftPatterns 4 ∧
    [0, 1, 2, 0] ∉ weakAscentAvoiders rightPatterns 4 ∧
    [0, 1, 0, 2] ∈ weakAscentAvoiders rightPatterns 4 ∧
    [0, 1, 0, 2] ∉ weakAscentAvoiders leftPatterns 4 := by
  unfold weakAscentAvoiders IsWeakAscentSeq
  decide

example : [0, 1, 1] ∉ weakAscentAvoiders leftPatterns 3 ∧
    [0, 1, 1] ∉ weakAscentAvoiders rightPatterns 3 ∧
    [0, 1, 0, 0] ∉ weakAscentAvoiders leftPatterns 4 ∧
    [0, 1, 0, 0] ∉ weakAscentAvoiders rightPatterns 4 ∧
    [0, 0, 2, 0, 1] ∉ weakAscentAvoiders leftPatterns 5 ∧
    [0, 0, 2, 0, 1] ∉ weakAscentAvoiders rightPatterns 5 ∧
    [0, 2] ∉ weakAscentAvoiders leftPatterns 2 ∧
    [0, 2] ∉ weakAscentAvoiders rightPatterns 2 := by
  unfold weakAscentAvoiders IsWeakAscentSeq
  decide

example : [0, 0, 2, 1] ∈ weakAscentAvoiders leftPatterns 4 ∧
    [0, 0, 2, 1] ∈ weakAscentAvoiders rightPatterns 4 ∧
    [0, 0, 2, 0, 3] ∈ weakAscentAvoiders rightPatterns 5 ∧
    [0, 0, 2, 3, 0] ∈ weakAscentAvoiders leftPatterns 5 := by
  unfold weakAscentAvoiders IsWeakAscentSeq
  decide

example : (weakAscentAvoiders leftPatterns 4).ncard = 12 ∧
    (weakAscentAvoiders rightPatterns 4).ncard = 12 := by
  have hset : weakAscentAvoiders leftPatterns 4 = (leftFour : Set (List ℕ)) := by
    ext w
    constructor
    · intro hw
      obtain ⟨a, b, c, d, rfl⟩ := List.length_eq_four.mp hw.1
      have ha : a = 0 := hw.2.1.1 (by simp)
      subst a
      have hb : b ≤ 1 := hw.2.1.2 1 (by simp)
      have hc : c ≤ 2 := by simpa [wordWeakAscents] using hw.2.1.2 2 (by simp)
      have hd : d ≤ 3 := by
        have hh := hw.2.1.2 3 (by simp)
        by_cases hbc : b ≤ c <;> simp [wordWeakAscents, hbc] at hh <;> omega
      interval_cases b <;> interval_cases c <;> interval_cases d
      all_goals first
        | exact of_decide_eq_true rfl
        | exfalso
          revert hw
          unfold weakAscentAvoiders IsWeakAscentSeq
          decide
    · intro hw
      simp only [Finset.mem_coe, leftFour, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals unfold weakAscentAvoiders IsWeakAscentSeq; decide
  have hleft : (weakAscentAvoiders leftPatterns 4).ncard = 12 := by
    rw [hset, Set.ncard_coe_finset]
    decide
  refine ⟨hleft, ?_⟩
  rw [← weakAscent_wilf_class99]
  exact hleft

end MathlibExtTest.Combinatorics.Enumerative.AscentSequenceQuadruplePatternsWeakAscentWilfClass99
