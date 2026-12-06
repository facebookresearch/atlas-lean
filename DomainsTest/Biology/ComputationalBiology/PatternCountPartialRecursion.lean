/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.PatternCountPartialRecursion
import Mathlib.Tactic.NormNum

/-!
# Tests for partial recursion for exact pattern-count distributions

An order-`1` source over `Bool` with starting probabilities `μ(true) = 3/5`, `μ(false) = 2/5` and
transition probabilities `π(true, ·) = (8/11, 3/11)`, `π(false, ·) = (5/7, 2/7)` (for
`(true, false)`): the law of the texts `true false false` and `true` and of the empty text; the
count of the pattern `true false` in `true false true true true false` after position `2`; the
probabilities `P(N₂ = 1)` and `P(N₂ = 0)` for the pattern `true`, and `P(N₀ = 0)`, all computed
from the definitions; and the automaton `lastLetter` over `Bool`, which recognizes `A* {true}` and
is non `1`-ambiguous, so it satisfies the automaton hypotheses of the main theorems for the
pattern `true` with `m = 1`.
-/

@[expose] public section

open Finset Cslib.Bioinformatics.Motifs.PatternCount
open Domains.Biology.ComputationalBiology.PatternCountPartialRecursion

namespace DomainsTest.Biology.ComputationalBiology.PatternCountPartialRecursion

/-- Starting probabilities of an order-`1` source over `Bool`: `μ(true) = 3/5`,
`μ(false) = 2/5`. -/
noncomputable def μ : List.Vector Bool 1 → ℝ := fun c => if c.toList = [true] then 3 / 5 else 2 / 5

/-- Transition probabilities: from `true`, `π(true, true) = 8/11` and `π(true, false) = 3/11`;
from `false`, `π(false, true) = 5/7` and `π(false, false) = 2/7`. -/
noncomputable def π : List.Vector Bool 1 → Bool → ℝ := fun c b =>
  if c.toList = [true] then (if b then 8 / 11 else 3 / 11) else (if b then 5 / 7 else 2 / 7)

/-- `P(X₁X₂X₃ = true false false) = μ(true) π(true, false) π(false, false) = 18/385`. -/
example : sourceProb μ π [true, false, false] = 18 / 385 := by
  simp [sourceProb, lastLetters, Fin.prod_univ_succ, μ, π]
  norm_num

/-- A text of length `m = 1` has the law of its first letter: `P(X₁ = true) = μ(true) = 3/5`. -/
example : sourceProb μ π [true] = 3 / 5 := by
  simp [sourceProb, μ]

/-- A text shorter than the order has law `0`. -/
example : sourceProb μ π [] = 0 := by
  simp [sourceProb]

-- Membership in `A* {w}` is the suffix relation.
theorem mem_top_mul_singleton (w y : List Bool) :
    y ∈ (⊤ : Language Bool) * {w} ↔ w <:+ y := by
  rw [Language.mem_mul]
  constructor
  · rintro ⟨a, -, b, hb, rfl⟩
    rw [show b = w from hb]
    exact List.suffix_append a w
  · rintro ⟨t, rfl⟩
    exact ⟨t, trivial, w, rfl, rfl⟩

/-- In `true false true true true false`, the pattern `true false` ends at positions `2` and `6`;
counting only positions after `2`, one occurrence remains. -/
example : occurrenceCount ({[true, false]} : Language Bool) 2
    [true, false, true, true, true, false] = 1 := by
  rw [occurrenceCount, Finset.card_filter]
  simp only [mem_top_mul_singleton]
  rw [show [true, false, true, true, true, false].length = 6 from rfl,
    show Finset.Ioc 2 6 = {3, 4, 5, 6} by decide]
  simp only [sum_boole, Nat.cast_id]
  decide

-- The occurrences of `true` after the first letter of a two-letter text.
theorem occurrenceCount_true_pair (a b : Bool) :
    occurrenceCount ({[true]} : Language Bool) 1 [a, b] = if b then 1 else 0 := by
  rw [occurrenceCount, Finset.card_filter]
  simp only [mem_top_mul_singleton]
  rw [show [a, b].length = 2 from rfl, show Finset.Ioc 1 2 = {2} by decide]
  cases a <;> cases b <;> decide

/-- With the pattern `true` and length `2`, `N₂ = 1` exactly when `X₂ = true`:
`P(N₂ = 1) = μ(false) π(false, true) + μ(true) π(true, true) = 2/7 + 24/55 = 278/385`. -/
example : countProb μ π ({[true]} : Language Bool) 2 1 = 278 / 385 := by
  rw [countProb, sum_words_succ, sum_words_succ]
  simp [words, occurrenceCount_true_pair, sourceProb, lastLetters, μ, π]
  norm_num

/-- `P(N₂ = 0) = μ(false) π(false, false) + μ(true) π(true, false) = 4/35 + 9/55 = 107/385`. -/
example : countProb μ π ({[true]} : Language Bool) 2 0 = 107 / 385 := by
  rw [countProb, sum_words_succ, sum_words_succ]
  simp [words, occurrenceCount_true_pair, sourceProb, lastLetters, μ, π]
  norm_num

/-- A length below the order carries no text of positive law: `P(N₀ = 0) = 0`. -/
example : countProb μ π ({[true]} : Language Bool) 0 0 = 0 := by
  simp [countProb, words, sourceProb]

/-- The automaton over `Bool` whose state is the last letter read (`false` before any letter),
with accepting state `true`: it recognizes the texts that end with `true`. -/
def lastLetter : DFA Bool Bool where
  step _ b := b
  start := false
  accept := {true}

-- `[true]` is a suffix of `x ++ [b]` exactly when `b = true`.
theorem singleton_true_suffix_append_iff (x : List Bool) (b : Bool) :
    [true] <:+ x ++ [b] ↔ b = true := by
  constructor
  · rintro ⟨t, ht⟩
    have := (List.append_inj' ht rfl).2
    simpa [eq_comm] using this
  · rintro rfl
    exact ⟨x, rfl⟩

/-- The automaton `lastLetter` recognizes `A* {true}`. -/
example : lastLetter.accepts = (⊤ : Language Bool) * {[true]} := by
  ext x
  rw [mem_top_mul_singleton, DFA.mem_accepts]
  rcases List.eq_nil_or_concat x with rfl | ⟨y, b, rfl⟩
  · simp [lastLetter, DFA.eval]
  · rw [List.concat_eq_append, DFA.eval_append_singleton, singleton_true_suffix_append_iff]
    simp [lastLetter]

/-- The automaton `lastLetter` is non `1`-ambiguous: only the word `q` of length `1` leads a
state to `q`. -/
example : IsNonAmbiguous lastLetter 1 := by
  intro q a ⟨ha, p, hpa⟩ b ⟨hb, p', hpb⟩
  obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp ha
  obtain ⟨d, rfl⟩ := List.length_eq_one_iff.mp hb
  simp only [DFA.evalFrom, List.foldl, lastLetter] at hpa hpb
  rw [hpa, hpb]

end DomainsTest.Biology.ComputationalBiology.PatternCountPartialRecursion
