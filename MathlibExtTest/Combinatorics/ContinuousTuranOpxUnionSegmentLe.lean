/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ContinuousTuranOpxUnionSegmentLe

/-!
# Tests for extending a pattern by a horizontal segment

Applications cover a two-point pattern with distinct horizontal and vertical coordinates,
a closed horizontal segment, zero extension, extension equal to the square's side length,
and extension longer than the square's side length.

## References

* Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Lemma 2.9
  (`integers-2024-A1-lem-2-9`).
-/

namespace MathlibExtTest.Combinatorics.ContinuousTuranOpxUnionSegmentLe

open Set MetaMathlibExt

example :
    opx 4 (({(0, 0), (1, 2)} : Set (ℝ × ℝ)) ∪ Icc 1 2 ×ˢ {2}) ≤
      opx 4 ({(0, 0), (1, 2)} : Set (ℝ × ℝ)) + 4 := by
  convert opx_union_segment_le (P := ({(0, 0), (1, 2)} : Set (ℝ × ℝ)))
    (x₀ := 1) (y₀ := 2) (c := 1) (n := 4) (by simp)
    (by rintro p (rfl | rfl) <;> norm_num) (by norm_num) (by norm_num) using 1 <;>
      norm_num

example : opx 5 ((Icc (-1 : ℝ) 1 ×ˢ {3}) ∪ Icc 1 3 ×ˢ {3}) ≤ 20 := by
  have hbase : opx 5 (Icc (-1 : ℝ) 1 ×ˢ {3}) = 10 := by
    convert opx_horizontal_segment (a := -1) (b := 3) (c := 2) (n := 5)
      (by norm_num) (by norm_num) using 1 <;> norm_num
  have h := opx_union_segment_le (P := Icc (-1 : ℝ) 1 ×ˢ {3})
    (x₀ := 1) (y₀ := 3) (c := 2) (n := 5) (by norm_num)
    (fun p hp => hp.1.2) (by norm_num) (by norm_num)
  rw [hbase] at h
  convert h using 1 <;> norm_num

example :
    opx 4 (({(0, 0), (1, 2)} : Set (ℝ × ℝ)) ∪ Icc 1 1 ×ˢ {2}) ≤
      opx 4 ({(0, 0), (1, 2)} : Set (ℝ × ℝ)) := by
  simpa only [add_zero, zero_mul] using
    opx_union_segment_le (P := ({(0, 0), (1, 2)} : Set (ℝ × ℝ)))
      (x₀ := 1) (y₀ := 2) (c := 0) (n := 4) (by simp)
      (by rintro p (rfl | rfl) <;> norm_num) (by norm_num) (by norm_num)

example :
    opx 4 (({(0, 0), (1, 2)} : Set (ℝ × ℝ)) ∪ Icc 1 5 ×ˢ {2}) ≤
      opx 4 ({(0, 0), (1, 2)} : Set (ℝ × ℝ)) + 16 := by
  convert opx_union_segment_le (P := ({(0, 0), (1, 2)} : Set (ℝ × ℝ)))
    (x₀ := 1) (y₀ := 2) (c := 4) (n := 4) (by simp)
    (by rintro p (rfl | rfl) <;> norm_num) (by norm_num) (by norm_num) using 1 <;>
      norm_num

example :
    opx 2 (({(4, 9), (5, 9)} : Set (ℝ × ℝ)) ∪ Icc 5 8 ×ˢ {9}) ≤
      opx 2 ({(4, 9), (5, 9)} : Set (ℝ × ℝ)) + 6 := by
  convert opx_union_segment_le (P := ({(4, 9), (5, 9)} : Set (ℝ × ℝ)))
    (x₀ := 5) (y₀ := 9) (c := 3) (n := 2) (by simp)
    (by rintro p (rfl | rfl) <;> norm_num) (by norm_num) (by norm_num) using 1 <;>
      norm_num

end MathlibExtTest.Combinatorics.ContinuousTuranOpxUnionSegmentLe
