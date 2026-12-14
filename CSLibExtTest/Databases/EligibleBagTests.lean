/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.EligibleBag

@[expose] public section

namespace Cslib.Databases.EligibleBagTests

open Cslib.Databases

/-- Observations `0` and `1`, with multiplicities `2` and `3`, each keyed by itself. -/
noncomputable def obs : ℕ →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 3

/-- Two grants for unit `0` and purpose `7`, with the half-open intervals `[1, 5)` and `[2, 6)`
and multiplicities `1` and `4`; unit `1` has no grant. -/
noncomputable def grants : Grant ℕ ℕ ℕ →₀ ℕ :=
  Finsupp.single (0, 7, 1, 5) 1 + Finsupp.single (0, 7, 2, 6) 4

theorem mem_support_grants (g : Grant ℕ ℕ ℕ) (hg : g ∈ grants.support) :
    g = (0, 7, 1, 5) ∨ g = (0, 7, 2, 6) := by
  have h := Finsupp.support_add hg
  rcases Finset.mem_union.1 h with h | h
  · exact Or.inl (Finset.mem_singleton.1 (Finsupp.support_single_subset h))
  · exact Or.inr (Finset.mem_singleton.1 (Finsupp.support_single_subset h))

/-- At time `3`, both grants cover unit `0` for purpose `7`. -/
theorem authorized_unit_zero : Authorized grants 0 3 7 :=
  ⟨(0, 7, 1, 5), by simp [grants], rfl, rfl, by decide, by decide⟩

/-- Two grants witness the match, yet the observation keeps its multiplicity `2`, not `2 * 2`. -/
theorem eligibleBag_unit_zero : eligibleBag obs id grants 3 7 0 = 2 := by
  rw [eligibleBag_apply]
  simp [authorized_unit_zero, obs]

/-- Unit `1` has no grant, so its observation does not survive. -/
theorem eligibleBag_unit_one : eligibleBag obs id grants 3 7 1 = 0 := by
  have h : ¬ Authorized grants 1 3 7 := by
    rintro ⟨g, hg, h1, -⟩
    rcases mem_support_grants g hg with rfl | rfl <;> simp at h1
  rw [eligibleBag_apply]
  simp [h]

/-- The interval is half open: at time `5` only the second grant covers the unit. -/
theorem authorized_at_five : Authorized grants 0 5 7 :=
  ⟨(0, 7, 2, 6), by simp [grants], rfl, rfl, by decide, by decide⟩

/-- The first grant alone does not cover time `5`: its interval `[1, 5)` is half open. -/
theorem not_authorized_first_grant_at_five :
    ¬ Authorized (Finsupp.single ((0 : ℕ), (7 : ℕ), (1 : ℕ), (5 : ℕ)) 1) 0 5 7 := by
  rintro ⟨g, hg, -, -, -, h⟩
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hg)] at h
  simp at h

/-- At time `6` neither interval, whose ends are `5` and `6`, contains the time. -/
theorem not_authorized_at_six : ¬ Authorized grants 0 6 7 := by
  rintro ⟨g, hg, -, -, -, h⟩
  rcases mem_support_grants g hg with rfl | rfl <;> simp at h

/-- A grant for another purpose does not match. -/
theorem not_authorized_other_purpose : ¬ Authorized grants 0 3 8 := by
  rintro ⟨g, hg, -, h, -⟩
  rcases mem_support_grants g hg with rfl | rfl <;> simp at h

/-- An empty interval never matches. -/
theorem not_authorized_empty_interval :
    ¬ Authorized (Finsupp.single ((0 : ℕ), (7 : ℕ), (4 : ℕ), (4 : ℕ)) 1) 0 4 7 := by
  rintro ⟨g, hg, -, -, h1, h2⟩
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hg)] at h2
  simp at h2

/-- The eligible bag of the observations is supported on the observations. -/
theorem support_eligibleBag_obs : (eligibleBag obs id grants 3 7).support ⊆ obs.support :=
  support_eligibleBag_subset obs id grants 3 7

end Cslib.Databases.EligibleBagTests
