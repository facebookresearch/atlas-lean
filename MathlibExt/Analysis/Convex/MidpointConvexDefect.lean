/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# From midpoint error to chord error

Subtract the chord and take the supremum of the excess along one segment. Every point
is halfway from one endpoint to another point of the same segment. Thus the supremum
is at most half itself plus the midpoint error. Continuous tents with peaks near the
left endpoint show why the resulting factor two cannot be reduced.
-/

public section

namespace MathlibExt.Analysis.Convex

open Set

/-- On a segment in a real vector space, suppose a real function is bounded above and
its value at every midpoint exceeds the average of the two values by at most `ε`.
Then at every weight in `[0,1]` its value exceeds the chord by at most `2 * ε`.
No topology on the vector space or regularity of the function is required. -/
theorem segment_le_of_midpoint_defect {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (x y : E) (ε : ℝ) (hb : BddAbove (f '' segment ℝ x y))
    (hm : ∀ u ∈ segment ℝ x y, ∀ v ∈ segment ℝ x y,
      f ((1 / 2 : ℝ) • (u + v)) ≤ (f u + f v) / 2 + ε)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    f ((1 - t) • x + t • y) ≤ (1 - t) * f x + t * f y + 2 * ε := by
  let p (s : ℝ) := (1 - s) • x + s • y
  let d (s : ℝ) := f (p s) - ((1 - s) * f x + s * f y)
  let S := d '' Icc (0 : ℝ) 1
  have mem (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : p s ∈ segment ℝ x y :=
    ⟨1 - s, s, sub_nonneg.mpr hs.2, hs.1, by ring, rfl⟩
  have bounded : BddAbove S := by
    obtain ⟨M, hM⟩ := hb
    refine ⟨M - min (f x) (f y), ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have h₁ := mul_le_mul_of_nonneg_left (min_le_left (f x) (f y)) (sub_nonneg.mpr hs.2)
    have h₂ := mul_le_mul_of_nonneg_left (min_le_right (f x) (f y)) hs.1
    exact sub_le_sub (hM (mem_image_of_mem f (mem s hs))) (by linarith)
  have upper (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : d s ≤ sSup S :=
    le_csSup bounded (mem_image_of_mem d hs)
  have halve : sSup S ≤ sSup S / 2 + ε := by
    apply csSup_le ⟨_, mem_image_of_mem d ht⟩
    rintro _ ⟨s, hs, rfl⟩
    rcases le_total (2 * s) 1 with h | h
    · have hu : 2 * s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], h⟩
      have hmid := hm x (left_mem_segment ℝ x y) _ (mem _ hu)
      have heq : (1 / 2 : ℝ) • (x + p (2 * s)) = p s := by unfold p; module
      rw [heq] at hmid
      have hbound := upper _ hu
      unfold d at hbound ⊢
      linarith
    · have hu : 2 * s - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hs.2]⟩
      have hmid := hm y (right_mem_segment ℝ x y) _ (mem _ hu)
      have heq : (1 / 2 : ℝ) • (y + p (2 * s - 1)) = p s := by unfold p; module
      rw [heq] at hmid
      have hbound := upper _ hu
      unfold d at hbound ⊢
      linarith
  have h := upper t ht
  unfold d p at h
  linarith

/-- For every real `c < 2` there is a continuous real function vanishing at `0` and `1`,
with midpoint error at most one from above on `[0,1]`, that exceeds `c` at an interior point. -/
theorem midpoint_defect_factor_sharp {c : ℝ} (hc : c < 2) :
    ∃ f : ℝ → ℝ, Continuous f ∧ f 0 = 0 ∧ f 1 = 0 ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        f ((x + y) / 2) ≤ (f x + f y) / 2 + 1) ∧ ∃ t ∈ Ioo (0 : ℝ) 1, c < f t := by
  obtain ⟨t, ht, hu⟩ := exists_between (show (0 : ℝ) < min 1 ((2 - c) / 2) from
    lt_min zero_lt_one (by linarith))
  obtain ⟨ht₁, ht₂⟩ := lt_min_iff.mp hu
  let a := 2 / t
  have ha : 0 ≤ a := div_nonneg (by norm_num) ht.le
  let f (s : ℝ) := min (a * s) (2 * (1 - s))
  refine ⟨f, by unfold f; fun_prop, by norm_num [f], by simp [f, min_eq_right ha], ?_,
    t, ⟨ht, ht₁⟩, ?_⟩
  · intro x hx y hy
    have left : f ((x + y) / 2) ≤ a * ((x + y) / 2) := min_le_left _ _
    have right : f ((x + y) / 2) ≤ 2 * (1 - (x + y) / 2) := min_le_right _ _
    have sign (s : ℝ) (hs : 0 ≤ s) : 0 ≤ a * s := mul_nonneg ha hs
    change f ((x + y) / 2) ≤ (min (a * x) (2 * (1 - x)) + min (a * y) (2 * (1 - y))) / 2 + 1
    rcases le_total (a * x) (2 * (1 - x)) with h | h
    · rw [min_eq_left h]
      rcases le_total (a * y) (2 * (1 - y)) with k | k
      · rw [min_eq_left k]; linarith
      · rw [min_eq_right k]; linarith [hx.1, sign x hx.1]
    · rw [min_eq_right h]
      rcases le_total (a * y) (2 * (1 - y)) with k | k
      · rw [min_eq_left k]; linarith [hy.1, sign y hy.1]
      · rw [min_eq_right k]; linarith
  · apply lt_min
    · rw [show a * t = 2 from div_mul_cancel₀ _ ht.ne']
      exact hc
    linarith

end MathlibExt.Analysis.Convex
