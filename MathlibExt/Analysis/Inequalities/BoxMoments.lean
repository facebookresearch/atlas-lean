/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Signed mass and moment in a box

A bound on each coordinate gives an inequality on the moment about every center. It
suffices to check centers among the given weights. At fixed total mass, a threshold
choice attains one such inequality with equality. Negation gives the other extreme,
and interpolation fills the interval in between.
-/

public section

namespace MathlibExt.Analysis.Inequalities

open Finset

variable {I : Type*} [Fintype I] [Nonempty I]

private theorem blend {l t u : ℝ} (hl : l ≤ t) (hu : t ≤ u) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ a * l + b * u = t := by
  rcases (hl.trans hu).eq_or_lt with he | hlt
  · exact ⟨1, 0, zero_le_one, le_rfl, by ring, by linarith⟩
  let b := (t - l) / (u - l)
  have hp := sub_pos.mpr hlt
  have hb : b ≤ 1 := (div_le_one hp).mpr (by linarith)
  have hmul : b * (u - l) = t - l := div_mul_cancel₀ _ hp.ne'
  exact ⟨1 - b, b, sub_nonneg.mpr hb, div_nonneg (sub_nonneg.mpr hl) hp.le,
    by ring, by linarith⟩

private theorem abs_blend {a b u v c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : |u| ≤ c) (hv : |v| ≤ c) : |a * u + b * v| ≤ c := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  calc a * |u| + b * |v| ≤ a * c + b * c :=
        add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
    _ = c := by rw [← add_mul, hab, one_mul]

omit [Nonempty I] in
private theorem centered_sum (w x : I → ℝ) (c : ℝ) :
    (∑ i, w i * x i) - c * (∑ i, x i) = ∑ i, (w i - c) * x i := by
  simp only [sub_mul, sum_sub_distrib, mul_sum]

/-- Given nonnegative capacities `b` on a nonempty finite type and real weights `w`,
every mass `s` of absolute value at most the total capacity is realized by coordinates
`|x i| ≤ b i` saturating the upper centered moment bound at some observed weight `w j`.
Weights may repeat and individual capacities may vanish. -/
theorem exists_saturating_box_threshold (w b : I → ℝ) (hb : ∀ i, 0 ≤ b i) (s : ℝ)
    (hs : |s| ≤ ∑ i, b i) :
    ∃ (j : I) (x : I → ℝ), (∀ i, |x i| ≤ b i) ∧ (∑ i, x i) = s ∧
      (∑ i, w i * x i) - w j * s = ∑ i, |w i - w j| * b i := by
  let hi (j i : I) := if w j ≤ w i then b i else -b i
  let lo (j i : I) := if w j < w i then b i else -b i
  let good := univ.filter fun j => s ≤ ∑ i, hi j i
  have hgood : good.Nonempty := by
    obtain ⟨k, _, hk⟩ := exists_min_image univ w univ_nonempty
    refine ⟨k, mem_filter.mpr ⟨mem_univ _, (abs_le.mp hs).2.trans ?_⟩⟩
    exact sum_le_sum fun i h => by simp [hi, hk i h]
  obtain ⟨j, hj, hmax⟩ := exists_max_image good w hgood
  have hhi : s ≤ ∑ i, hi j i := (mem_filter.mp hj).2
  have hlo : ∑ i, lo j i ≤ s := by
    let above := univ.filter fun k => w j < w k
    by_cases h : above.Nonempty
    · obtain ⟨k, hk, hmin⟩ := exists_min_image above w h
      have he : lo j = hi k := by
        funext i
        have iff : w j < w i ↔ w k ≤ w i :=
          ⟨fun hi' => hmin i (mem_filter.mpr ⟨mem_univ _, hi'⟩),
            fun hki => ((mem_filter.mp hk).2).trans_le hki⟩
        simp only [lo, hi, iff]
      rw [he]
      by_contra! hlt
      exact ((mem_filter.mp hk).2).not_ge (hmax k (mem_filter.mpr ⟨mem_univ _, hlt.le⟩))
    · have he (i : I) : lo j i = -b i := by
        have hn : ¬w j < w i := fun hlt => h ⟨i, mem_filter.mpr ⟨mem_univ _, hlt⟩⟩
        exact ite_eq_right hn
      simp only [he, sum_neg_distrib]
      exact (abs_le.mp hs).1
  obtain ⟨a, d, ha, hd, had, hm⟩ := blend hlo hhi
  let x (i : I) := a * lo j i + d * hi j i
  have mass : ∑ i, x i = s := by simpa only [x, sum_add_distrib, ← mul_sum] using hm
  refine ⟨j, x, fun i => abs_blend ha hd had ?_ ?_, mass, ?_⟩
  · unfold lo
    split <;> simp [abs_of_nonneg (hb i)]
  · unfold hi
    split <;> simp [abs_of_nonneg (hb i)]
  · rw [← mass, centered_sum]
    refine sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy (w i) (w j) with hl | he | hu
    · have hxi : x i = -b i := by
        simp only [x, lo, hi, ite_eq_right hl.not_gt, ite_eq_right hl.not_ge,
          ← add_mul, had, one_mul]
      rw [hxi, abs_of_nonpos (sub_nonpos.mpr hl.le), neg_mul, mul_neg]
    · simp [he]
    · have hxi : x i = b i := by
        simp only [x, lo, hi, ite_eq_left hu, ite_eq_left hu.le, ← add_mul, had, one_mul]
      rw [hxi, abs_of_nonneg (sub_nonneg.mpr hu.le)]

/-- For a nonempty finite family of nonnegative capacities `b` and arbitrary real weights
`w`, a signed mass `s` and first moment `t` can be realized simultaneously with `|x i| ≤ b i`
if and only if the mass bound holds and, for each observed weight `w j`, the absolute moment
about it is at most the sum of the capacities times their distances to `w j`. -/
theorem exists_box_moments_iff (w b : I → ℝ) (hb : ∀ i, 0 ≤ b i) (s t : ℝ) :
    (∃ x : I → ℝ, (∀ i, |x i| ≤ b i) ∧ (∑ i, x i) = s ∧ (∑ i, w i * x i) = t) ↔
    |s| ≤ (∑ i, b i) ∧ ∀ j, |t - w j * s| ≤ ∑ i, |w i - w j| * b i := by
  constructor
  · rintro ⟨x, hx, rfl, rfl⟩
    refine ⟨(abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hx i), fun j => ?_⟩
    rw [centered_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _)
  · rintro ⟨hs, ht⟩
    obtain ⟨j, u, hu, hsu, htu⟩ := exists_saturating_box_threshold w b hb s hs
    obtain ⟨k, v, hv, hsv, htv⟩ := exists_saturating_box_threshold w b hb (-s) (by simpa)
    have upper : t ≤ ∑ i, w i * u i := by linarith only [htu, (abs_le.mp (ht j)).2]
    have lower : -(∑ i, w i * v i) ≤ t := by linarith only [htv, (abs_le.mp (ht k)).1]
    obtain ⟨a, d, ha, hd, had, hm⟩ := blend lower upper
    refine ⟨fun i => a * (-v i) + d * u i, fun i => abs_blend ha hd had ?_ (hu i), ?_, ?_⟩
    · simpa using hv i
    · rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_neg_distrib, hsv, hsu,
        neg_neg, ← add_mul, had, one_mul]
    · simp only [mul_add, mul_left_comm (w _) a, mul_left_comm (w _) d, mul_neg,
        sum_add_distrib, sum_neg_distrib, ← mul_sum]
      linarith only [hm]

end MathlibExt.Analysis.Inequalities
