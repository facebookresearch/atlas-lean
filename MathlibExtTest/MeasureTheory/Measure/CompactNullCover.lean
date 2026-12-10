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
