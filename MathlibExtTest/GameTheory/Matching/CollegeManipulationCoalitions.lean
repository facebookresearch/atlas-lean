/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.CollegeManipulation.Coalitions

/-!
# Tests for `MathlibExt.GameTheory.Matching.CollegeManipulation.Coalitions`

* A coalition of one college manipulates exactly when the college gains (`GainsFrom`) from some
  report of a quota from `1` to its true quota, as in Definition 1 of the source.
* The empty coalition never manipulates.
* A dropping strategy of a coalition is a joint report, and the true lists and quotas are a
  dropping strategy of every coalition.
-/

namespace MathlibExtTest.GameTheory.Matching.CollegeManipulationCoalitions

open MathlibExt.Order MathlibExt.GameTheory.Matching.CollegeAdmissions
open MathlibExt.GameTheory.Matching.RuralHospitals

variable {S C : Type*} [Fintype S] [DecidableEq S] [DecidableEq C]

example (M : ResponsiveMarket S C) (φ : Mechanism S C) (c : C) :
    (M.coalition φ {c}).Manipulates ↔
      ∃ (P : StrictTotalOrder (Option S)) (k : ℕ), 1 ≤ k ∧ k ≤ M.quota c ∧ M.GainsFrom φ c P k := by
  simp only [ResponsiveMarket.coalition, Finset.mem_singleton, forall_eq, exists_eq_left,
    Finset.piecewise_singleton, ResponsiveMarket.GainsFrom]
  constructor
  · rintro ⟨P', q', ⟨h1, h2⟩, h⟩
    rw [Finset.piecewise_singleton] at h
    exact ⟨P' c, q' c, h1, h2, h⟩
  · rintro ⟨P, k, h1, h2, h⟩
    refine ⟨fun _ => P, fun _ => k, ⟨h1, h2⟩, ?_⟩
    rw [Finset.piecewise_singleton]
    exact h

example (M : ResponsiveMarket S C) (φ : Mechanism S C) : ¬ (M.coalition φ ∅).Manipulates := by
  simp [ResponsiveMarket.coalition]

example (M : ResponsiveMarket S C) (φ : Mechanism S C) (K : Finset C)
    (P' : C → StrictTotalOrder (Option S)) (q' : C → ℕ)
    (h : (M.coalition φ K).IsDroppingStrategy P' q') : (M.coalition φ K).IsJointReport P' q' :=
  fun c hc => by
    rw [(h c hc).1]
    exact ⟨M.quota_pos c, le_rfl⟩

example (M : ResponsiveMarket S C) (φ : Mechanism S C) (K : Finset C) :
    (M.coalition φ K).IsDroppingStrategy M.collegePrefs M.quota :=
  fun _ _ => ⟨rfl, fun _ h => h, fun _ _ _ _ => Iff.rfl⟩

end MathlibExtTest.GameTheory.Matching.CollegeManipulationCoalitions
