/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.SocialChoice.ParticipatoryBudgeting
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for participatory budgeting with approval ballots and project costs

A committee instance: three voters, three projects of unit cost and budget `2`, where voters `0`
and `1` approve project `0` and voter `2` approves projects `1` and `2`. The outcome `{1, 2}` fails
EJR, the outcome `{0, 1}` satisfies it, and so satisfies the additive notions for approval
utilities. A one-voter instance with costs `1` and `3`, budget `3` and utilities `1/2` and `1`:
the outcome `{0}` fails EJR for additive utilities but satisfies EJR up to one project.
-/

open MathlibExt.GameTheory.SocialChoice.ParticipatoryBudgeting
open MathlibExt.GameTheory.SocialChoice.ParticipatoryBudgeting.PBInstance

namespace MathlibExtTest.GameTheory.SocialChoice.ParticipatoryBudgeting

/-- The ballots of the committee instance. -/
def ballots : Fin 3 → Finset (Fin 3) := ![{0}, {0}, {1, 2}]

/-- Three voters, three projects of unit cost and budget `2`. -/
noncomputable def committee : PBInstance (Fin 3) (Fin 3) where
  cost := fun _ => 1
  budget := 2
  ballot := ballots
  cost_pos := fun _ => one_pos
  budget_pos := two_pos

/-- The budget of the committee instance is the natural number `2`. -/
theorem committee_budget : committee.budget = ((2 : ℕ) : ℝ) := by norm_num [committee]

/-- The four items of `unitCost_committeeElection` for the committee instance. -/
theorem committee_unitCost :
    (∀ W : Finset (Fin 3), committee.IsFeasibleOutcome W ↔ W.card ≤ 2) ∧
    (∀ (N' : Finset (Fin 3)) (T : Finset (Fin 3)), committee.IsCohesiveGroup N' T ↔
      N'.Nonempty ∧ (∀ i ∈ N', T ⊆ committee.ballot i) ∧
        T.card * Fintype.card (Fin 3) ≤ 2 * N'.card) ∧
    (∀ W : Finset (Fin 3), committee.SatisfiesApprovalEJR W ↔
      ∀ (ℓ : ℕ) (S : Finset (Fin 3)), S.Nonempty → ℓ * Fintype.card (Fin 3) ≤ 2 * S.card →
        ℓ ≤ (S.inf committee.ballot).card → ∃ i ∈ S, ℓ ≤ (committee.ballot i ∩ W).card) ∧
    (0 < Fintype.card (Fin 3) → ∀ W : Finset (Fin 3), committee.SatisfiesApprovalEJR W →
      MathlibExt.GameTheory.SocialChoice.ApprovalCommittee.ProvidesJR committee.ballot 2 W) :=
  committee.unitCost_committeeElection (fun _ => rfl) committee_budget

/-- Voter `2` approves one project of `{0, 1}`, so its approval utility for `{0, 1}` is `1`. -/
example : ∑ p ∈ ({0, 1} : Finset (Fin 3)), approvalUtility ballots 2 p = 1 := by
  rw [sum_approvalUtility]
  exact_mod_cast (by decide : (ballots 2 ∩ {0, 1}).card = 1)

/-- The empty group is not cohesive. -/
example : ¬ committee.IsCohesiveGroup ∅ ∅ := fun h => Finset.not_nonempty_empty h.1

/-- Voters `0` and `1` form a `{0}`-cohesive group. -/
theorem cohesive_01 : committee.IsCohesiveGroup {0, 1} {0} :=
  (committee_unitCost.2.1 _ _).2 ⟨by decide, by decide, by simp⟩

/-- `{1, 2}` is a feasible outcome that fails EJR. -/
example : committee.IsFeasibleOutcome {1, 2} ∧ ¬ committee.SatisfiesApprovalEJR {1, 2} := by
  refine ⟨(committee_unitCost.1 _).2 (by decide), fun h => ?_⟩
  obtain ⟨i, hi, h⟩ := h _ _ cohesive_01
  revert h
  fin_cases hi <;> decide

/-- `{0, 1}` is a feasible outcome satisfying EJR. -/
theorem satisfiesApprovalEJR_01 :
    committee.IsFeasibleOutcome {0, 1} ∧ committee.SatisfiesApprovalEJR {0, 1} := by
  refine ⟨(committee_unitCost.1 _).2 (by decide), (committee_unitCost.2.2.1 _).2 ?_⟩
  have key : ∀ S : Finset (Fin 3), ∀ ℓ ∈ Finset.range 4, S.Nonempty → ℓ * 3 ≤ 2 * S.card →
      ℓ ≤ (S.inf ballots).card → ∃ i ∈ S, ℓ ≤ (ballots i ∩ {0, 1}).card := by decide
  intro ℓ S hS hℓ hcard
  have h3 : (S.inf committee.ballot).card ≤ 3 := (Finset.card_le_univ _).trans (by simp)
  exact key S ℓ (Finset.mem_range.2 (by omega)) hS (by simpa using hℓ) hcard

/-- With the approval utilities, `{0, 1}` satisfies EJR and EJR up to one project. -/
example : committee.SatisfiesAdditiveEJR (approvalUtility committee.ballot) {0, 1} ∧
    committee.SatisfiesAdditiveEJRUpToOne (approvalUtility committee.ballot) {0, 1} := by
  have h := committee.satisfiesAdditiveEJR_approvalUtility_iff {0, 1}
  exact ⟨h.2.2 satisfiesApprovalEJR_01.2, h.1.1 (h.2.2 satisfiesApprovalEJR_01.2)⟩

/-- `{0, 1}` provides justified representation for the ballots and committee size `2`. -/
example : MathlibExt.GameTheory.SocialChoice.ApprovalCommittee.ProvidesJR ballots 2 {0, 1} :=
  committee_unitCost.2.2.2 (by decide) _ satisfiesApprovalEJR_01.2

/-! ### Additive utilities -/

/-- One voter, costs `1` and `3`, budget `3`. -/
noncomputable def knapsack : PBInstance (Fin 1) (Fin 2) where
  cost := ![1, 3]
  budget := 3
  ballot := fun _ => Finset.univ
  cost_pos := fun p => by fin_cases p <;> norm_num
  budget_pos := by norm_num

/-- Utilities `1/2` and `1`. -/
noncomputable def util : Fin 1 → Fin 2 → ℝ := fun _ => ![1 / 2, 1]

/-- `{0}` fails EJR for these utilities: the voter is `(α, {1})`-cohesive for `α = (0, 1)`. -/
example : ¬ knapsack.SatisfiesAdditiveEJR util {0} := by
  intro h
  obtain ⟨i, -, h⟩ := h ![0, 1] {1} Finset.univ
    ⟨Finset.univ_nonempty, fun p => by fin_cases p <;> norm_num, by simp [knapsack],
      fun i _ p hp => by simp at hp; subst hp; simp [util]⟩
  simp [util] at h
  norm_num at h

/-- `{0}` satisfies EJR up to one project for these utilities, adding project `1`. -/
example : knapsack.SatisfiesAdditiveEJRUpToOne util {0} := by
  rintro α T N' ⟨hne, hα, hcost, -⟩
  obtain ⟨i, hi⟩ := hne
  refine ⟨i, hi, Or.inr ⟨1, ?_⟩⟩
  have hN' : (N'.card : ℝ) ≤ 1 := by exact_mod_cast (Finset.card_le_univ N').trans (by simp)
  have hT : T ≠ Finset.univ := by
    rintro rfl
    simp only [knapsack, Fin.sum_univ_two, Fintype.card_fin] at hcost
    norm_num at hcost
    linarith
  have hcard : T.card ≤ 1 := by
    have h := Finset.card_lt_card (Finset.ssubset_univ_iff.2 hT)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    omega
  have hle : ∑ p ∈ T, α p ≤ 1 :=
    calc ∑ p ∈ T, α p ≤ ∑ _p ∈ T, (1 : ℝ) := Finset.sum_le_sum fun p _ => (hα p).2
      _ = T.card := by simp
      _ ≤ 1 := by exact_mod_cast hcard
  have hW : ∑ p ∈ insert (1 : Fin 2) {0}, util i p = 3 / 2 := by
    rw [Finset.sum_insert (by decide)]
    simp [util]
    norm_num
  rw [hW]
  linarith

end MathlibExtTest.GameTheory.SocialChoice.ParticipatoryBudgeting
