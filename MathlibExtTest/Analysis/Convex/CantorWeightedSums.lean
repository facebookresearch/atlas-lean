/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Convex.CantorWeightedSums
import MathlibExt.MeasureTheory.Measure.Lebesgue.CantorFunction

open Set CantorWeightedSums

-- Jiří Lebl, Basic Analysis II, v6.3, §10.3, Exercise 10.3.11, p. 116, https://www.jirka.org/ra/.
-- Main's interval result supplies the exercise itself; the sum need not share that property.
example {a b : ℝ} (hab : a < b) : ∃ x ∈ Ioo a b, x ∉ cantorSet := by
  by_contra! h
  have H := subsingleton_of_ordConnected_of_subset_cantorSet ordConnected_Ioo h
  obtain ⟨x, hax, hxb⟩ := exists_between hab
  obtain ⟨y, hxy, hyb⟩ := exists_between hxb
  exact hxy.ne (H ⟨hax, hxb⟩ ⟨hax.trans hxy, hyb⟩)

-- Equal scales and the 3:1 endpoint both fill their convex hull.
example : image2 (· + ·) cantorSet cantorSet = Icc (0 : ℝ) 2 := by
  simpa only [one_mul, show (1 : ℝ) + 1 = 2 by norm_num] using
    (interval_iff (a := 1) (b := 1) zero_le_one le_rfl).mpr (by norm_num)

example : image2 (fun x y : ℝ => x + 3 * y) cantorSet cantorSet = Icc 0 4 := by
  simpa only [one_mul, show (1 : ℝ) + 3 = 4 by norm_num] using
    (interval_iff (a := 1) (b := 3) zero_le_one (by norm_num)).mpr (by norm_num)

-- An unbalanced projection is not merely a proper subset. Its two closed components can
-- be computed exactly, including the endpoints of the open gap (4,6).
example : image2 (fun x y : ℝ => x + 9 * y) cantorSet cantorSet = Icc 0 4 ∪ Icc 6 10 := by
  have h := finite_stage (a := 1) (b := 9) zero_le_one 1 (by norm_num) (by norm_num)
  simp only [one_mul] at h; rw [h, preCantorSet_succ, preCantorSet_zero]
  ext z; constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    obtain ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ := hy
    · left; constructor <;> linarith [hx.1, hx.2, hv.1, hv.2]
    · right; constructor <;> linarith [hx.1, hx.2, hv.1, hv.2]
  · rintro (hz | hz)
    · have hv : z / 4 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
      exact ⟨_, hv, _, Or.inl ⟨_, hv, rfl⟩, by ring⟩
    · have hv : (z - 6) / 4 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
      exact ⟨_, hv, _, Or.inr ⟨_, hv, rfl⟩, by ring⟩

-- Any point from the smaller solid interval can be absorbed, even beyond the full-interval band.
example {a b u y : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hu : u ∈ Icc 0 1) (hy : y ∈ cantorSet) :
    ∃ x ∈ cantorSet, ∃ z ∈ cantorSet, a * x + b * z = a * u + b * y := by
  apply mem_image2.mp
  rw [fill_smaller ha hab]; exact ⟨u, hu, y, hy, rfl⟩
