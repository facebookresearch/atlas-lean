/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.SocialChoice.GreedyManipulation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Sanity checks for greedy manipulation

Three candidates `Fin 3`, target `0`, scan order `[0, 1, 2]`. `bordaTrial` is a list-level Borda
trial score (points `2 - position` from each fixed ballot and from the manipulator's ballot). It
is a computable stand-in for `positionalTrialScore`; their agreement is a frozen bridge
obligation, not checked here. Every check below is closed by evaluation or by a reduction to the
six complete ballots; none uses a frozen `sorry`.

* `borda_success`: greedy returns `[0, 2, 1]`, a three-way tie, so the target is a co-winner;
  `borda_success_not_unique`: no ballot makes it the unique winner, so `≤` must stay `≤`.
* `borda_failure`: greedy returns `none`, and `borda_failure_no_ballot`: no ballot works.
* `revScore`: reverse-position score (weights `0, 1, 2`, no fixed ballots), not BTT monotone.
  Greedy fails although `[1, 2, 0]` makes the target win, so the monotonicity hypothesis of
  `greedyManipulation_isSome_iff` cannot be dropped.
-/

namespace MathlibExtTest.GameTheory.SocialChoice.GreedyManipulation

open MathlibExt.GameTheory.SocialChoice
open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile)

/-- The six complete ballots on three candidates. -/
def rankings3 : List (List (Fin 3)) :=
  [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]

/-- Every complete ballot on `Fin 3` is one of the six. -/
theorem mem_rankings3 {r : List (Fin 3)} (hr : IsRanking r) : r ∈ rankings3 := by
  obtain ⟨hnd, hall⟩ := hr
  have hle : r.length ≤ 3 := by simpa using hnd.length_le_card
  have hge : 3 ≤ r.length := by
    have h1 : (Finset.univ : Finset (Fin 3)) ⊆ r.toFinset :=
      fun a _ => List.mem_toFinset.2 (hall a)
    have h2 := Finset.card_le_card h1
    rw [Finset.card_univ, Fintype.card_fin] at h2
    exact h2.trans (List.toFinset_card_le r)
  rcases r with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
  · simp at hge
  · simp at hge
  · simp at hge
  · clear hle hge hall
    revert hnd
    revert a b c
    decide
  · simp at hle

/-- List-level Borda trial score on `Fin 3`. -/
def bordaTrial (fixed : List (List (Fin 3))) (r : List (Fin 3)) (a : Fin 3) : ℤ :=
  (fixed.map fun v => 2 - (v.idxOf a : ℤ)).sum + (2 - (r.idxOf a : ℤ))

/-- The list-level Borda trial score is BTT monotone for every list of fixed ballots. -/
theorem bordaTrial_bttMonotone (fixed : List (List (Fin 3))) :
    BTTMonotone (bordaTrial fixed) := by
  intro r r' hr hr' a hsub
  have key : ∀ r ∈ rankings3, ∀ r' ∈ rankings3, ∀ a : Fin 3,
      (∀ b : Fin 3, r.idxOf a < r.idxOf b → r'.idxOf a < r'.idxOf b) →
      r'.idxOf a ≤ r.idxOf a := by decide
  have h := key r (mem_rankings3 hr) r' (mem_rankings3 hr') a hsub
  unfold bordaTrial
  have h' : (r'.idxOf a : ℤ) ≤ r.idxOf a := by exact_mod_cast h
  linarith

/-! ### Success with a three-way tie -/

/-- Fixed ballots `1 ≻ 0 ≻ 2` and `2 ≻ 1 ≻ 0`: scores `0 ↦ 1`, `1 ↦ 3`, `2 ↦ 2`. -/
def fixedA : List (List (Fin 3)) := [[1, 0, 2], [2, 1, 0]]

/-- Candidate `1` fails the slot-two test, `2` passes, then `1` passes the last slot. -/
theorem borda_success : greedyManipulation [0, 1, 2] (0 : Fin 3) (bordaTrial fixedA) =
    some [0, 2, 1] := by
  decide

/-- The returned ballot is complete and the target is a co-winner. -/
theorem borda_success_spec :
    IsRanking ([0, 2, 1] : List (Fin 3)) ∧ ScoreWinner (bordaTrial fixedA) 0 [0, 2, 1] := by
  unfold IsRanking ScoreWinner
  decide

/-- No complete ballot makes the target the unique winner in this election. -/
theorem borda_success_not_unique :
    ¬ ∃ r, IsRanking r ∧ ∀ a, a ≠ 0 → bordaTrial fixedA r a < bordaTrial fixedA r 0 := by
  rintro ⟨r, hr, hw⟩
  have key : ∀ r ∈ rankings3,
      ¬ ∀ a : Fin 3, a ≠ 0 → bordaTrial fixedA r a < bordaTrial fixedA r 0 := by decide
  exact key r (mem_rankings3 hr) hw

/-- On the returned ballot all three candidates score `3` under `bordaTrial fixedA`. -/
theorem borda_success_scores :
    bordaTrial fixedA [0, 2, 1] 0 = 3 ∧ bordaTrial fixedA [0, 2, 1] 1 = 3 ∧
    bordaTrial fixedA [0, 2, 1] 2 = 3 := by
  decide


/-- The two fixed ballots of `fixedA` as a native profile. -/
def nativeFixedA : Profile (Fin 3) (Fin 2) :=
  ![ballotOfRanking ⟨[1, 0, 2], by unfold IsRanking; decide⟩,
    ballotOfRanking ⟨[2, 1, 0], by unfold IsRanking; decide⟩]

/-- On the native profile, adding the returned ballot `0 ≻ 2 ≻ 1` gives every candidate
Borda score `3` under the public positional API. -/
theorem native_borda_returned (a : Fin 3) :
    scoringScore (fun k => (2 : ℤ) - k)
      (addBallot nativeFixedA (ballotOfRanking ⟨[0, 2, 1], by unfold IsRanking; decide⟩)) a
      = 3 := by
  rw [← positionalTrialScore_eq_scoringScore]
  fin_cases a <;> simp [positionalTrialScore, scoringScore, nativeFixedA,
    Fin.sum_univ_succ, rankAbove_ballotOfRanking]

/-! ### Correct failure -/

/-- Fixed ballots `1 ≻ 2 ≻ 0` and `2 ≻ 1 ≻ 0`: scores `0 ↦ 0`, `1 ↦ 3`, `2 ↦ 3`. -/
def fixedB : List (List (Fin 3)) := [[1, 2, 0], [2, 1, 0]]

-- Greedy fails at the second slot: both remaining candidates score `4` on their trial
-- completions, above the target's threshold `2`.
/-- Greedy fails. -/
theorem borda_failure : greedyManipulation [0, 1, 2] (0 : Fin 3) (bordaTrial fixedB) = none := by
  decide

/-- No complete ballot makes the target a co-winner in this election. -/
theorem borda_failure_no_ballot :
    ¬ ∃ r, IsRanking r ∧ ScoreWinner (bordaTrial fixedB) 0 r := by
  rintro ⟨r, hr, hw⟩
  have key : ∀ r ∈ rankings3,
      ¬ ∀ a : Fin 3, bordaTrial fixedB r a ≤ bordaTrial fixedB r 0 := by decide
  exact key r (mem_rankings3 hr) hw

/-! ### The monotonicity hypothesis cannot be dropped -/

/-- Reverse-position score: a candidate's points are its 0-based position on the manipulator's
ballot (weights `0, 1, 2`), with no fixed ballots. -/
def revScore (r : List (Fin 3)) (a : Fin 3) : ℤ := r.idxOf a

/-- Greedy fails: once the target is first, either rival placed second outscores it. -/
theorem revScore_greedy : greedyManipulation [0, 1, 2] (0 : Fin 3) revScore = none := by
  decide

/-- Yet the ballot `1 ≻ 2 ≻ 0` makes the target a winner. -/
theorem revScore_manip :
    IsRanking ([1, 2, 0] : List (Fin 3)) ∧ ScoreWinner revScore 0 [1, 2, 0] := by
  unfold IsRanking ScoreWinner
  decide

/-- Under the reverse-position score the target strictly beats both rivals on `1 ≻ 2 ≻ 0`. -/
theorem revScore_manip_strict :
    revScore [1, 2, 0] 1 < revScore [1, 2, 0] 0 ∧ revScore [1, 2, 0] 2 < revScore [1, 2, 0] 0 := by
  decide

/-- The reverse-position score is not BTT monotone: the target's below-set grows from `∅`
under `1 ≻ 2 ≻ 0` to `{1, 2}` under `0 ≻ 1 ≻ 2`, while its score drops from `2` to `0`. -/
theorem revScore_not_bttMonotone : ¬ BTTMonotone revScore := by
  intro h
  have := h [1, 2, 0] [0, 1, 2] (by unfold IsRanking; decide) (by unfold IsRanking; decide) 0
    (by decide)
  revert this
  decide

/-- Without monotonicity, the equivalence of `greedyManipulation_isSome_iff` fails. -/
theorem revScore_iff_fails :
    ¬ ((greedyManipulation [0, 1, 2] (0 : Fin 3) revScore).isSome = true ↔
      ∃ r, IsRanking r ∧ ScoreWinner revScore 0 r) := by
  intro h
  have := h.2 ⟨[1, 2, 0], revScore_manip⟩
  rw [revScore_greedy] at this
  exact absurd this (by decide)

end MathlibExtTest.GameTheory.SocialChoice.GreedyManipulation
