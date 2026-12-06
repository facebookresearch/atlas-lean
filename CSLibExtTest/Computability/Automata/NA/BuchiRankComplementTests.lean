/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.NA.BuchiRankComplement
import Mathlib.Tactic.IntervalCases

/-!
# Tests for rank-based complementation of Büchi automata

On a two-state automaton accepting the words with infinitely many `1`s, the complement for rank
bound `4` accepts the constant word `0` by a run whose level rankings give the non-accepting
state the odd rank `1`, and rejects the constant word `1`. With rank bound `0` the complement
rejects the constant word `0` as well, so the bound in `language_rankComplement` cannot be
dropped. The size of the complement is checked against the bound of
`buchi_complement_bounded` for small numbers of states, and that theorem is checked to have the
statement of the deferred statement it replaces.
-/

@[expose] public section

namespace Cslib.BuchiRankComplementTests

open Automata Automata.NA Automata.NA.Buchi Automata.ωAcceptor Filter

/-- The deterministic automaton over `Fin 2` whose state is the last letter read (initially `0`),
with accepting state `1`: it accepts the words with infinitely many `1`s. -/
def lastLetter : Buchi (Fin 2) (Fin 2) where
  Tr _ σ q' := q' = σ
  start := {0}
  accept := {1}

/-- The constant word `0`. -/
def zeros : ωSequence (Fin 2) := ωSequence.const 0

/-- The constant word `1`. -/
def ones : ωSequence (Fin 2) := ωSequence.const 1

/-- The complement accepts `zeros`, by the run that stays in the state with support `{0}`, empty
obligation set and rank `1` on every state: the odd rank keeps the obligation sets empty. -/
example : zeros ∈ language (lastLetter.rankComplement 4) := by
  refine ⟨ωSequence.const ⟨{0}, ∅, fun _ => 1⟩, ⟨?_, fun _ => ?_⟩, ?_⟩
  · exact mem_rankComplement_start.2 ⟨by simp [lastLetter], rfl⟩
  · refine rankComplement_tr.2 ⟨fun q hq q' hq' => ?_, fun q hq hacc => ?_, fun q' => ?_⟩
    · simp only [zeros, lastLetter, ωSequence.get_const] at hq'
      simp [ωSequence.get_const, hq']
    · simp only [ωSequence.get_const, Finset.mem_singleton] at hq
      simp [lastLetter, hq] at hacc
    · simp [ωSequence.get_const]
  · exact Frequently.of_forall fun _ => mem_rankComplement_accept.2 rfl

/-- The complement rejects `ones`, which `lastLetter` accepts by the run `0, 1, 1, …`. -/
example : ones ∉ language (lastLetter.rankComplement 4) := by
  rw [language_rankComplement lastLetter (by simp), ωLanguage.mem_compl, not_not]
  refine ⟨⟨fun i => if i = 0 then 0 else 1⟩, ⟨rfl, fun i => ?_⟩, ?_⟩
  · change (if i + 1 = 0 then (0 : Fin 2) else 1) = ones i
    simp [ones, ωSequence.get_const]
  · refine frequently_atTop.2 fun i => ⟨i + 1, by omega, ?_⟩
    change (if i + 1 = 0 then (0 : Fin 2) else 1) ∈ ({1} : Set (Fin 2))
    simp

/-- With rank bound `0`, every rank is the even rank `0`, so after the first transition the state
`0` stays in the obligation sets on `zeros`: the complement rejects `zeros`, which `lastLetter`
also rejects. So `language_rankComplement` needs a large enough rank bound. -/
example : zeros ∉ language (lastLetter.rankComplement 0) ∧ zeros ∉ language lastLetter := by
  constructor
  · rintro ⟨ys, ⟨hy0, hytr⟩, hyacc⟩
    have hS : ∀ i, (0 : Fin 2) ∈ (ys i).support := by
      intro i
      induction i with
      | zero => exact (mem_rankComplement_start.1 hy0).1 0 rfl
      | succ i ih => exact ((rankComplement_tr.1 (hytr i)).1 0 ih 0 rfl).1
    have hO : ∀ i, (0 : Fin 2) ∈ (ys (i + 1)).owing := by
      intro i
      refine ((rankComplement_tr.1 (hytr i)).2.2 0).2 ⟨hS _, by simp [Fin.val_eq_zero], ?_⟩
      by_cases h : (ys i).owing = ∅
      · exact Or.inl h
      · obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.2 h
        exact Or.inr ⟨q, hq, rfl⟩
    obtain ⟨i, hi1, hi⟩ := frequently_atTop.1 hyacc 1
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have := hO j
    rw [mem_rankComplement_accept.1 hi] at this
    simp at this
  · rintro ⟨rs, ⟨hr0, hrtr⟩, hracc⟩
    obtain ⟨i, hi1, hi⟩ := frequently_atTop.1 hracc 1
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have htr : rs (j + 1) = zeros j := hrtr j
    simp [htr, zeros, ωSequence.get_const, lastLetter] at hi

/-- The complement of an automaton with `2` states and rank bound `4` has
`2 ^ 2 * 2 ^ 2 * 5 ^ 2 = 400` states. -/
example : Fintype.card (RankState (Fin 2) 4) = 400 := by
  rw [card_rankState, Fintype.card_fin]
  norm_num

/-- For up to `6` states, the complement `rankComplement a (2 * n)` has at most
`2 ^ (4 * n * (Nat.log2 (n + 1) + 1))` states, the bound of `buchi_complement_bounded` with
`c = 4`. -/
example : ∀ n ≤ 6, Fintype.card (RankState (Fin n) (2 * n)) ≤
    2 ^ (4 * n * (Nat.log2 (n + 1) + 1)) := by
  intro n hn
  rw [card_rankState, Fintype.card_fin]
  interval_cases n <;> decide

/-- `buchi_complement_bounded` has the statement of the deferred statement it replaces. -/
example : ∃ c : ℕ, ∀ (n k : ℕ) (a : Buchi (Fin n) (Fin k)),
    ∃ m : ℕ, m ≤ 2 ^ (c * n * (Nat.log2 (n + 1) + 1)) ∧
      ∃ b : Buchi (Fin m) (Fin k), language b = (language a)ᶜ :=
  buchi_complement_bounded

end Cslib.BuchiRankComplementTests
