/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.LogicProgramming.BoundedRankedProgram

/-!
# Tests for boundedness of ranked ground definite programs

The program `p ← q`, `r ← p` with ranks `0, 1, 2` for `q, p, r`, which reaches its least model in
three rounds on every input; and the program `0 ←`, `n + 2 ← n` over `ℕ`, which has a rank into `ℕ`
but none below a fixed bound, and reaches its least model in no finite number of rounds.
-/

namespace CSLibExtTest.Languages.LogicProgramming.BoundedRankedProgram

open Cslib.LogicProgramming

/-- Three propositional atoms. -/
private inductive Atom
  | p
  | q
  | r

open Atom

/-- The program `p ← q`, `r ← p`. -/
private def chain : Set (DefiniteClause Atom) :=
  {⟨p, [q]⟩, ⟨r, [p]⟩}

/-- The rank `q ↦ 0`, `p ↦ 1`, `r ↦ 2`. -/
private def rank : Atom → ℕ
  | q => 0
  | p => 1
  | r => 2

/-- Every body atom of `p ← q`, `r ← p` has smaller rank than its head. -/
private theorem rank_chain : ∀ c ∈ chain, ∀ b ∈ c.body, rank b < rank c.head := by
  rintro c (rfl | rfl) b hb <;> simp_all [rank]

/-- For every input `I`, three rounds of naive evaluation of `p ← q`, `r ← p` reach the least
model. -/
example (I : Set Atom) :
    (immediateConsequence (chain ∪ factClauses I))^[3] ∅ = leastModel (chain ∪ factClauses I) :=
  iterate_immediateConsequence_eq_leastModel_of_rank rank (fun a ↦ by cases a <;> simp [rank])
    rank_chain I

/-- On the input `{q}`, the least model of `p ← q`, `r ← p` contains `r`. -/
example : r ∈ leastModel (chain ∪ factClauses {q}) := by
  rw [← iterate_immediateConsequence_eq_leastModel_of_rank rank (d := 3)
    (fun a ↦ by cases a <;> simp [rank]) rank_chain {q}]
  simp [chain, factClauses, immediateConsequence]

/-- The infinite program `0 ←` and `n + 2 ← n` for every `n : ℕ`. -/
private def evens : Set (DefiniteClause ℕ) :=
  {c | c = ⟨0, []⟩ ∨ ∃ n, c = ⟨n + 2, [n]⟩}

/-- The identity of `ℕ` puts every body atom of `0 ←`, `n + 2 ← n` below its head, but its values
have no upper bound. -/
example : ∀ c ∈ evens, ∀ b ∈ c.body, b < c.head := by
  rintro c (rfl | ⟨n, rfl⟩) b hb
  · simp at hb
  · obtain rfl : b = n := by simpa using hb
    show b < b + 2
    omega

/-- Every even number lies in the least model of `0 ←`, `n + 2 ← n`. -/
private theorem two_mul_mem_leastModel (n : ℕ) : 2 * n ∈ leastModel evens := by
  have hM := (leastModel_characterization evens).2.1.1
  induction n with
  | zero => exact hM ⟨0, []⟩ (Or.inl rfl) (by simp)
  | succ n ih =>
    have h := hM ⟨2 * n + 2, [2 * n]⟩ (Or.inr ⟨2 * n, rfl⟩) (by simpa using ih)
    rwa [show 2 * n + 2 = 2 * (n + 1) by omega] at h

/-- The `n`-th iterate for `0 ←`, `n + 2 ← n` contains only numbers below `2 n`. -/
private theorem iterate_subset (n : ℕ) :
    (immediateConsequence evens)^[n] ∅ ⊆ {m | m < 2 * n} := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rintro _ ⟨c, (rfl | ⟨k, rfl⟩), rfl, hb⟩
    · simp
    · have := ih (hb k (by simp))
      simp only [Set.mem_ofPred_eq] at this ⊢
      omega

/-- On the empty input, no finite number of rounds of naive evaluation of `0 ←`, `n + 2 ← n`
reaches the least model: the bound in the rank hypothesis cannot be dropped. -/
example (n : ℕ) :
    (immediateConsequence (evens ∪ factClauses ∅))^[n] ∅ ≠ leastModel (evens ∪ factClauses ∅) := by
  have h₀ : evens ∪ factClauses (∅ : Set ℕ) = evens := by simp [factClauses]
  rw [h₀]
  intro h
  exact lt_irrefl (2 * n) (iterate_subset n (h ▸ two_mul_mem_leastModel n))

end CSLibExtTest.Languages.LogicProgramming.BoundedRankedProgram
