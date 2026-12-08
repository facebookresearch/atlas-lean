/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ContinuousTuranOpxStackedSegmentsIsBigO

/-!
# Tests for the upper bound for stacked horizontal segments

Concrete instances of `MetaMathlibExt.opx_stacked_segments_isBigO`: two stacked segments
and three stacked segments with non-degenerate side lengths, and the two-segment bound
restated for the equal-sign pattern `Set.Icc 0 s ×ˢ {c, 2 * c}`.
-/

namespace MathlibExtTest.Combinatorics.ContinuousTuranOpxStackedSegmentsIsBigO

open MetaMathlibExt

example : (fun n : ℝ => opx n {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 2 ∧
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ 2 ∧ p.2 = i * 1}) =O[Filter.atTop]
    (fun n : ℝ => (2 : ℝ) ^ (1 / 2 : ℝ) * n ^ (2 - 1 / 2 : ℝ)) := by
  have h := opx_stacked_segments_isBigO (t := 2) (s := (2 : ℝ)) (c := (1 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  simpa using h

example : (fun n : ℝ => opx n {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 3 ∧
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ 3 ∧ p.2 = i * 2}) =O[Filter.atTop]
    (fun n : ℝ => (3 : ℝ) ^ (1 / 3 : ℝ) * n ^ (2 - 1 / 3 : ℝ)) := by
  have h := opx_stacked_segments_isBigO (t := 3) (s := (3 : ℝ)) (c := (2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  simpa using h

example {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    (fun n : ℝ => opx n (Set.Icc 0 s ×ˢ {c, 2 * c})) =O[Filter.atTop]
      (fun n : ℝ => s ^ (1 / 2 : ℝ) * n ^ (2 - 1 / 2 : ℝ)) := by
  have hP : {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 s ∧ ∃ i : ℕ, 1 ≤ i ∧ i ≤ 2 ∧ p.2 = i * c} =
      Set.Icc 0 s ×ˢ {c, 2 * c} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hp1, i, hi1, hi2, hpi⟩
      refine ⟨hp1, ?_⟩
      interval_cases i <;> simp_all
    · rintro ⟨hp1, h | h⟩
      · exact ⟨hp1, 1, le_rfl, by norm_num, by simpa using h⟩
      · exact ⟨hp1, 2, by norm_num, le_rfl, by exact_mod_cast h⟩
  have h := opx_stacked_segments_isBigO (t := 2) (s := s) (c := c) (by norm_num) hs hc
  rw [hP] at h
  simpa using h

end MathlibExtTest.Combinatorics.ContinuousTuranOpxStackedSegmentsIsBigO
