/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.UncoveredSet
import Mathlib.Tactic.FinCases

/-! Checks for `MathlibExt.GameTheory.SocialChoice.uncoveredSet_properties` on the
three-voter Condorcet profile and on a unanimous profile with a Condorcet winner
over three alternatives. -/

namespace MathlibExtTest.GameTheory.UncoveredSet

open MathlibExt.GameTheory.SocialChoice
open MathlibExt.GameTheory.SocialChoice.CondorcetCycle
open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile StrictTotalOrder)

theorem test_odd : Odd (Fintype.card (Fin 3)) := by decide

theorem test_nonempty : (uncoveredSet condorcetProfile).Nonempty :=
  (uncoveredSet_properties condorcetProfile test_odd).1

theorem test_winners_subset : ∀ a ∈ winners (copelandScore condorcetProfile),
    a ∈ uncoveredSet condorcetProfile :=
  fun a ha => (uncoveredSet_properties condorcetProfile test_odd).2.1 a ha

theorem test_mem_uncovered : 0 ∈ uncoveredSet condorcetProfile := by
  simp only [uncoveredSet, Set.mem_ofPred_eq]
  intro b
  fin_cases b
  · simp only [Covers]
    rintro ⟨h, -⟩
    exact not_majority_both _ 0 0 h h
  · simp only [Covers]
    rintro ⟨h, -⟩
    exact condorcet_nmaj10 h
  · simp only [Covers]
    rintro ⟨-, hall⟩
    exact not_majority_both _ 2 1 (hall 1 condorcet_maj01) condorcet_maj12

theorem test_two_step : ∃ c : Fin 3,
    MajorityPrefers condorcetProfile 0 c ∧ MajorityPrefers condorcetProfile c 2 := by
  have h := (uncoveredSet_properties condorcetProfile test_odd).2.2 0
    test_mem_uncovered 2
  rcases h with h | h | h
  · exact absurd h (by decide)
  · exact absurd h condorcet_nmaj02
  · exact h

/-- Strict order ranking `Fin 3` by value, so `0` is on top. -/
def uniOrder : StrictTotalOrder (Fin 3) where
  lt := fun a b => a.val < b.val
  irrefl := fun a => Nat.lt_irrefl _
  trans := fun h1 h2 => Nat.lt_trans h1 h2
  total := fun {a b} hne => by
    have hval : a.val ≠ b.val := fun h => hne (Fin.val_injective h)
    exact lt_or_gt_of_ne hval

/-- Unanimous profile: every voter ranks `0 ≻ 1 ≻ 2`. -/
def uniProfile : Profile (Fin 3) (Fin 3) := fun _ => uniOrder

theorem uni_sup01 : supporters uniProfile 0 1 = Finset.univ := by
  ext i
  fin_cases i <;> simp [supporters, uniProfile, uniOrder]

theorem uni_sup02 : supporters uniProfile 0 2 = Finset.univ := by
  ext i
  fin_cases i <;> simp [supporters, uniProfile, uniOrder]

theorem uni_sup12 : supporters uniProfile 1 2 = Finset.univ := by
  ext i
  fin_cases i <;> simp [supporters, uniProfile, uniOrder]

theorem uni_sup10 : supporters uniProfile 1 0 = ∅ := by
  ext i
  fin_cases i <;> simp [supporters, uniProfile, uniOrder]

theorem uni_sup20 : supporters uniProfile 2 0 = ∅ := by
  ext i
  fin_cases i <;> simp [supporters, uniProfile, uniOrder]

theorem uni_sup21 : supporters uniProfile 2 1 = ∅ := by
  ext i
  fin_cases i <;> simp [supporters, uniProfile, uniOrder]

theorem uni_card01 : (supporters uniProfile 0 1).card = 3 := by
  rw [uni_sup01, Finset.card_univ, Fintype.card_fin]

theorem uni_card02 : (supporters uniProfile 0 2).card = 3 := by
  rw [uni_sup02, Finset.card_univ, Fintype.card_fin]

theorem uni_card12 : (supporters uniProfile 1 2).card = 3 := by
  rw [uni_sup12, Finset.card_univ, Fintype.card_fin]

theorem uni_card10 : (supporters uniProfile 1 0).card = 0 := by
  rw [uni_sup10, Finset.card_empty]

theorem uni_card20 : (supporters uniProfile 2 0).card = 0 := by
  rw [uni_sup20, Finset.card_empty]

theorem uni_card21 : (supporters uniProfile 2 1).card = 0 := by
  rw [uni_sup21, Finset.card_empty]

theorem uni_maj01 : MajorityPrefers uniProfile 0 1 := by
  unfold MajorityPrefers
  rw [uni_card01]
  simp [Fintype.card_fin]

theorem uni_maj02 : MajorityPrefers uniProfile 0 2 := by
  unfold MajorityPrefers
  rw [uni_card02]
  simp [Fintype.card_fin]

theorem uni_maj12 : MajorityPrefers uniProfile 1 2 := by
  unfold MajorityPrefers
  rw [uni_card12]
  simp [Fintype.card_fin]

theorem uni_nmaj10 : ¬ MajorityPrefers uniProfile 1 0 := by
  unfold MajorityPrefers
  rw [uni_card10]
  simp [Fintype.card_fin]

theorem uni_nmaj20 : ¬ MajorityPrefers uniProfile 2 0 := by
  unfold MajorityPrefers
  rw [uni_card20]
  simp [Fintype.card_fin]

theorem uni_nmaj21 : ¬ MajorityPrefers uniProfile 2 1 := by
  unfold MajorityPrefers
  rw [uni_card21]
  simp [Fintype.card_fin]

theorem test_uni_covers : Covers uniProfile 0 1 := by
  refine ⟨uni_maj01, fun c hc => ?_⟩
  fin_cases c
  · exact absurd hc uni_nmaj10
  · exact absurd hc (fun h => not_majority_both _ 1 1 h h)
  · exact uni_maj02

theorem test_uni_covered_out : 1 ∉ uncoveredSet uniProfile := by
  simp only [uncoveredSet, Set.mem_ofPred_eq]
  intro hall
  exact hall 0 test_uni_covers

open Classical in
theorem uni_wins0 :
    Finset.univ.filter (fun b => MajorityPrefers uniProfile 0 b) = {1, 2} := by
  ext b
  fin_cases b
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact iff_of_false (fun h => not_majority_both _ 0 0 h h) (by decide)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact iff_of_true uni_maj01 (Or.inl rfl)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact iff_of_true uni_maj02 (Or.inr rfl)

open Classical in
theorem uni_losses0 :
    Finset.univ.filter (fun b => MajorityPrefers uniProfile b 0) = ∅ := by
  ext b
  fin_cases b
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty]
    exact iff_of_false (fun h => not_majority_both _ 0 0 h h) not_false
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty]
    exact iff_of_false uni_nmaj10 not_false
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty]
    exact iff_of_false uni_nmaj20 not_false

open Classical in
theorem uni_wins1 :
    Finset.univ.filter (fun b => MajorityPrefers uniProfile 1 b) = {2} := by
  ext b
  fin_cases b
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact iff_of_false uni_nmaj10 (by decide)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact iff_of_false (fun h => not_majority_both _ 1 1 h h) (by decide)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact iff_of_true uni_maj12 rfl

open Classical in
theorem uni_losses1 :
    Finset.univ.filter (fun b => MajorityPrefers uniProfile b 1) = {0} := by
  ext b
  fin_cases b
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact iff_of_true uni_maj01 rfl
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact iff_of_false (fun h => not_majority_both _ 1 1 h h) (by decide)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact iff_of_false uni_nmaj21 (by decide)

open Classical in
theorem uni_wins2 :
    Finset.univ.filter (fun b => MajorityPrefers uniProfile 2 b) = ∅ := by
  ext b
  fin_cases b
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty]
    exact iff_of_false uni_nmaj20 not_false
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty]
    exact iff_of_false uni_nmaj21 not_false
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty]
    exact iff_of_false (fun h => not_majority_both _ 2 2 h h) not_false

open Classical in
theorem uni_losses2 :
    Finset.univ.filter (fun b => MajorityPrefers uniProfile b 2) = {0, 1} := by
  ext b
  fin_cases b
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact iff_of_true uni_maj02 (Or.inl rfl)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact iff_of_true uni_maj12 (Or.inr rfl)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact iff_of_false (fun h => not_majority_both _ 2 2 h h) (by decide)

theorem uni_score0 : copelandScore uniProfile 0 = 2 := by
  unfold copelandScore
  rw [uni_wins0, uni_losses0]
  decide

theorem uni_score1 : copelandScore uniProfile 1 = 0 := by
  unfold copelandScore
  rw [uni_wins1, uni_losses1]
  decide

theorem uni_score2 : copelandScore uniProfile 2 = -2 := by
  unfold copelandScore
  rw [uni_wins2, uni_losses2]
  decide

theorem test_uni_winner : 0 ∈ winners (copelandScore uniProfile) := by
  simp only [winners, Finset.mem_filter, Finset.mem_univ, true_and]
  intro b
  fin_cases b
  · exact le_refl _
  · change copelandScore uniProfile 1 ≤ copelandScore uniProfile 0
    rw [uni_score1, uni_score0]
    decide
  · change copelandScore uniProfile 2 ≤ copelandScore uniProfile 0
    rw [uni_score2, uni_score0]
    decide

theorem test_uni_winner_uncovered : 0 ∈ uncoveredSet uniProfile :=
  (uncoveredSet_properties uniProfile test_odd).2.1 0 test_uni_winner

theorem test_uni_direct : MajorityPrefers uniProfile 0 1 := by
  have h := (uncoveredSet_properties uniProfile test_odd).2.2 0
    test_uni_winner_uncovered 1
  have hneq : (0 : Fin 3) ≠ 1 := by decide
  have htwo : ¬ ∃ c : Fin 3,
      MajorityPrefers uniProfile 0 c ∧ MajorityPrefers uniProfile c 1 := by
    rintro ⟨c, hc1, hc2⟩
    fin_cases c
    · exact not_majority_both _ 0 0 hc1 hc1
    · exact not_majority_both _ 1 1 hc2 hc2
    · exact uni_nmaj21 hc2
  rcases h with h | h | h
  · exact absurd h hneq
  · exact h
  · exact absurd h htwo

end MathlibExtTest.GameTheory.UncoveredSet
