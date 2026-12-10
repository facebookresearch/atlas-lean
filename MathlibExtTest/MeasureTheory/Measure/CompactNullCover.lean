/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.Measure.CompactNullCover

open CompactNullCover Metric MeasureTheory Set

-- A cover of two distinct points has one common radius, even for a small total cost.
example : ∃ (r : ℝ) (P : Finset ℝ), 0 < r ∧ r < 1 / 3 ∧ ↑P ⊆ ({0, 1} : Set ℝ) ∧
    ({0, 1} : Set ℝ) ⊆ ⋃ p ∈ P, ball p r ∧ ∑ p ∈ P, volume.real (ball p r) < 1 / 10 := by
  have hfin := (finite_singleton (1 : ℝ)).insert 0
  exact exists_ball_cover_sum_measure_lt volume hfin.isCompact (hfin.measure_zero _)
    (by norm_num) (by norm_num)

-- In dimension zero the radius to the zeroth power is one. An empty null set has no centres.
example : ∃ (r : ℝ) (P : Finset (EuclideanSpace ℝ (Fin 0))),
    0 < r ∧ r < 1 ∧ P = ∅ ∧ (P.card : ℝ) * r ^ 0 < 1 := by
  obtain ⟨r, P, hr, hr', hP, _, hsum⟩ := exists_euclidean_ball_cover_card_mul_pow_lt (n := 0)
    (K := ∅) isCompact_empty (by simp) (ε := 1) (δ := 1) one_pos one_pos
  exact ⟨r, P, hr, hr', Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => hP hx), hsum⟩

-- The centre of a cube that covers a singleton and is constrained to that set must be that point.
example : ∃ (r : ℝ) (P : Finset (Fin 2 → ℝ)), 0 < r ∧ r < 1 ∧ 0 ∈ P ∧
    (P.card : ℝ) * (2 * r) ^ 2 < 1 / 4 := by
  obtain ⟨r, P, hr, hr', hP, hc, hsum⟩ := exists_cube_cover_card_mul_pow_lt
    (K := ({0} : Set (Fin 2 → ℝ))) isCompact_singleton (measure_singleton _) (ε := 1 / 4)
    (δ := 1) (by norm_num) one_pos
  obtain ⟨p, hp, _⟩ := mem_iUnion₂.mp (hc (mem_singleton (0 : Fin 2 → ℝ)))
  exact ⟨r, P, hr, hr', (mem_singleton_iff.mp (hP hp)) ▸ hp, hsum⟩

-- Both kinds of covers in the textbook statement apply to the same singleton in the Euclidean plane.
example : (∃ (k : ℕ) (l u : Fin k → Fin 2 → ℝ),
    (∃ j, ∀ i, (0 : ℝ) ∈ Ioo (l j i) (u j i)) ∧ ∑ j, ∏ i, (u j i - l j i) < 1) ∧
    (∃ (k : ℕ) (c : Fin k → EuclideanSpace ℝ (Fin 2)) (r : Fin k → ℝ),
    (∃ j, 0 ∈ ball (c j) (r j)) ∧ (∀ j, 0 < r j ∧ r j < 1 / 2) ∧ ∑ j, (r j) ^ 2 < 1) := by
  obtain ⟨hbox, hball⟩ := exists_finite_rectangle_and_ball_covers
    (K := ({0} : Set (EuclideanSpace ℝ (Fin 2)))) isCompact_singleton (measure_singleton _)
  obtain ⟨k, l, u, _, hcov, hsum⟩ := hbox 1 one_pos
  obtain ⟨m, c, r, hr, hc, hcost⟩ := hball 1 one_pos (1 / 2) (by norm_num)
  exact ⟨⟨k, l, u, mem_iUnion.mp (hcov (mem_singleton _)), hsum⟩,
    ⟨m, c, r, mem_iUnion.mp (hc (mem_singleton _)), hr, hcost⟩⟩
