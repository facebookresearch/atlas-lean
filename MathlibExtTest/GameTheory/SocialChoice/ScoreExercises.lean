/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.SocialChoice.GreedyManipulation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # From a score to a winner

Three voters submit `ABC`, two submit `BCA`. Plurality and Borda both use the same ranks,
but assign different weights and elect different candidates. Source: Zwicker (2016), §§2.2–2.4.
-/

namespace MathlibExtTest.GameTheory.SocialChoice.ScoreExercises

open MathlibExt.GameTheory.SocialChoice
open ArrowWanted (Profile)

/-- An integer score on a nonempty finite set of alternatives always has a winner. -/
public theorem exists_score_winner {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (score : X → ℤ) : (winners score).Nonempty := by
  classical
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ score Finset.univ_nonempty
  exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun y => hx y (Finset.mem_univ y)⟩⟩

private def abc : {l : List (Fin 3) // IsRanking l} := ⟨[0, 1, 2], by unfold IsRanking; decide⟩
private def bca : {l : List (Fin 3) // IsRanking l} := ⟨[1, 2, 0], by unfold IsRanking; decide⟩
private def ballot : Fin 5 → {l : List (Fin 3) // IsRanking l} := ![abc, abc, abc, bca, bca]
private def profile : Profile (Fin 3) (Fin 5) := fun i => ballotOfRanking (ballot i)

private theorem score_as_sum (w : ℕ → ℤ) (c : Fin 3) :
    scoringScore w profile c = ∑ i, w ((ballot i).1.idxOf c) := by
  simp only [scoringScore, profile, rankAbove_ballotOfRanking]

private def plurality (r : ℕ) : ℤ := if r = 0 then 1 else 0
private def borda (r : ℕ) : ℤ := 2 - r

private theorem scores : ∀ c : Fin 3,
    scoringScore plurality profile c = ![3, 2, 0] c ∧
    scoringScore borda profile c = ![6, 7, 2] c := by
  simp only [score_as_sum]
  decide +kernel

-- The same five strict ballots give different unique winners.
example : winners (scoringScore plurality profile) = {0} ∧
    winners (scoringScore borda profile) = {1} := by
  constructor
  · ext x
    simp only [winners, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    simp only [(scores _).1]
    revert x
    decide
  · ext x
    simp only [winners, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    simp only [(scores _).2]
    revert x
    decide

-- Nonempty does not mean resolute: equal scores elect all candidates.
example : winners (fun _ : Fin 3 => (4 : ℤ)) = Finset.univ := by
  classical
  ext x
  simp [winners]

/-- A fixed-priority choice from the tied set `{A,B}` cannot commute with swapping `A` and `B`.
The set of co-winners is neutral; a deterministic choice *from that set alone* need not be. -/
public theorem no_neutral_choice_from_binary_tie (choose : Finset Bool → Bool) :
    ¬ (∀ s, s.Nonempty → choose (s.image (!·)) = !(choose s)) := by
  intro hn
  have image_all : (Finset.univ : Finset Bool).image (!·) = Finset.univ := by decide
  have h := hn Finset.univ Finset.univ_nonempty
  rw [image_all] at h
  exact Bool.not_ne_self _ h.symm

end MathlibExtTest.GameTheory.SocialChoice.ScoreExercises
