/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.ProportionalJustifiedRepresentation

open MathlibExt.GameTheory.SocialChoice.ApprovalCommittee

-- Two voters approve `{0, 1, 2}` and `{0, 1, 3}` among five candidates; the committee size is 2.
private def ballots : Fin 2 → Finset (Fin 5) := ![{0, 1, 2}, {0, 1, 3}]

-- The two voters form a 2-cohesive group: 2 voters, at least `2 * 2 / 2`, sharing `0` and `1`.
example : (cohesiveGroup ballots 2 (by decide) (by simp) 2 (by decide) le_rfl).1 Finset.univ := by
  rw [(cohesiveGroup _ _ _ _ _ _ _).2]
  decide

-- A single voter is 1-cohesive but not 2-cohesive.
example : (cohesiveGroup ballots 2 (by decide) (by simp) 1 le_rfl (by decide)).1 {0} ∧
    ¬ (cohesiveGroup ballots 2 (by decide) (by simp) 2 (by decide) le_rfl).1 {0} := by
  rw [(cohesiveGroup _ _ _ _ _ _ _).2, (cohesiveGroup _ _ _ _ _ _ _).2]
  decide

-- The committee `{2, 3}` provides PJR: the ballots of the two voters contain both its members.
example : ProvidesPJR ballots 2 (by decide) (by simp) {2, 3} := by
  refine ⟨by decide, fun ℓ hℓ hℓk N hN => ?_⟩
  rw [(cohesiveGroup _ _ _ _ _ _ _).2] at hN
  rcases (by omega : ℓ = 1 ∨ ℓ = 2) with rfl | rfl <;> revert N <;> decide

-- The committee `{0, 4}` does not: the ballots of the 2-cohesive pair of voters contain only one
-- of its members. It still provides justified representation, which asks only for one.
example : ¬ ProvidesPJR ballots 2 (by decide) (by simp) {0, 4} := by
  rintro ⟨-, h⟩
  have h2 := h 2 (by decide) le_rfl Finset.univ (by rw [(cohesiveGroup _ _ _ _ _ _ _).2]; decide)
  revert h2
  decide

example : ProvidesJR ballots 2 {0, 4} := by
  rw [providesJR_iff_forall_mul_uncoveredSupport_lt]
  decide

-- A set with other than `k` members does not provide PJR.
example : ¬ ProvidesPJR ballots 2 (by decide) (by simp) {0, 1, 2, 3} :=
  fun h => absurd h.1 (by decide)

-- With no voters the empty group is cohesive, so no set provides PJR.
example (A : Empty → Finset (Fin 2)) (W : Finset (Fin 2)) :
    ¬ ProvidesPJR A 1 le_rfl (by simp) W := by
  rintro ⟨-, h⟩
  have h1 := h 1 le_rfl le_rfl ∅ (by rw [(cohesiveGroup _ _ _ _ _ _ _).2]; simp)
  simp at h1
