/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.EmpiricalConvexHullCover
import Mathlib.Tactic.NormNum

open InformationTheory Finset Metric

namespace MathlibExtTest.InformationTheory.EmpiricalConvexHullCover

-- With T = {-1,1} and ε = r = 1, no vertex samples are needed. The count forces one
-- center, and distances to the two endpoints identify that center as zero.
example : ∃ N : Finset ℝ, N = {0} ∧
    ∀ x ∈ convexHull ℝ ({-1, 1} : Set ℝ), ∃ z ∈ N, dist x z ≤ 1 := by
  classical
  let T : Finset ℝ := {-1, 1}
  have hb : (T : Set ℝ) ⊆ closedBall 0 1 := by
    intro x hx
    simp only [T, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> norm_num [mem_closedBall, Real.dist_eq]
  obtain ⟨N, -, hcard, hcover⟩ := exists_empirical_convexHull_cover T (by simp [T]) 0 hb
    (by norm_num : (0 : ℝ) < 1) le_rfl
  have h1 : N.card ≤ 1 := by simpa using hcard
  obtain ⟨u, hu, hlu⟩ := hcover (-1) (subset_convexHull ℝ _ (by simp [T]))
  obtain ⟨v, hv, hrv⟩ := hcover 1 (subset_convexHull ℝ _ (by simp [T]))
  obtain rfl := card_le_one_iff.mp h1 hu hv
  simp only [Real.dist_eq, abs_le] at hlu hrv
  have hz : u = 0 := by linarith
  exact ⟨N, eq_singleton_iff_unique_mem.mpr ⟨hz ▸ hu, fun z hz' ↦
    (card_le_one_iff.mp h1 hz' hu).trans hz⟩, by simpa [T] using hcover⟩

-- With two vertices, r=1 and ε=1/2, stars and bars counts four multisets of three
-- samples. The resulting centers belong to the hull even if the supplied center need not.
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (T : Finset H)
    (ht : T.card = 2) (c : H) (hb : (T : Set H) ⊆ closedBall c 1) :
    ∃ N : Finset H, (N : Set H) ⊆ convexHull ℝ (T : Set H) ∧ N.card ≤ 4 ∧
      ∀ x ∈ convexHull ℝ (T : Set H), ∃ z ∈ N, dist x z ≤ 1 / 2 := by
  obtain ⟨N, hN, hcard, hcover⟩ := exists_empirical_convexHull_cover T
    (card_pos.mp (by omega)) c hb (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  exact ⟨N, hN, by norm_num [ht, Nat.choose] at hcard; exact hcard, hcover⟩

end MathlibExtTest.InformationTheory.EmpiricalConvexHullCover
