/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.RealNumbers.SumsetCoveringRadius
import Mathlib.Algebra.Order.CompleteField
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! # Sumset extrema, sparse endpoint sets and strict improvement by an interior point -/

open Set Finset Metric Bornology Real
open scoped Pointwise

namespace SumsetCoveringRadiusTest

-- Jiří Lebl, Basic Analysis I, v6.3, §1.2, Exercise 1.2.9, p. 35, https://www.jirka.org/ra/.
-- The pointwise sum contains all pairwise sums. The original exercise does not assume that
-- extrema are attained, and none of the endpoint assumptions below are used in this test.
example {A B : Set ℝ} (ha : A.Nonempty) (hb : B.Nonempty) (hA : IsBounded A) (hB : IsBounded B) :
    IsBounded (A + B) ∧ sSup (A+B) = sSup A + sSup B ∧ sInf (A+B) = sInf A + sInf B :=
  ⟨isBounded_iff_bddBelow_bddAbove.mpr ⟨hA.bddBelow.add hB.bddBelow, hA.bddAbove.add hB.bddAbove⟩,
    csSup_add ha hA.bddAbove hb hB.bddAbove, csInf_add ha hA.bddBelow hb hB.bddBelow⟩

private def widths (k : ℕ) : ℝ := if k < 2 then 1 else 6

private lemma positive (k : ℕ) : 0 ≤ widths k := by unfold widths; split <;> norm_num

private lemma sorted : Monotone widths := by
  intro i j hij; dsimp only [widths]; split_ifs <;> norm_num; omega

-- For widths 1,1,6 the first two indices can both contribute. The largest missing interval
-- is (2,6), and the best radius is 2 rather than half the largest width, namely 3.
example (r : ℝ) (hr : 0 ≤ r) :
    (∀ t ∈ Set.Icc 0 8, ∃ s ⊆ Finset.range 3, |t - ∑ i ∈ s, widths i| ≤ r) ↔ 2 ≤ r := by
  have ht : (∑ i ∈ Finset.range 3, widths i) = 8 := by norm_num [sum_range_succ, widths]
  rw [← ht, subset_sum_cover_radius_iff widths 3 (fun i _ ↦ positive i) (sorted.monotoneOn _) hr]
  constructor
  · intro h; have H := h 2 (by decide); norm_num [widths, sum_range_succ] at H; linarith
  · intro h k hk; interval_cases k <;> norm_num [widths, sum_range_succ] <;> linarith

-- Endpoint sets need not start at zero: for any allowed translations the uniform threshold
-- is still 2. This tests necessity when the requested radius is smaller and sufficiency at 2.
example (l : ℕ → ℝ) (r : ℝ) (hr : 0 ≤ r) :
    (∀ A : ℕ → Set ℝ, (∀ i < 3, (l i ∈ A i ∧ l i + widths i ∈ A i) ∧
      A i ⊆ Set.Icc (l i) (l i + widths i)) →
      ∀ x ∈ Set.Icc (∑ i ∈ Finset.range 3, l i) (∑ i ∈ Finset.range 3, (l i + widths i)),
        ∃ y ∈ ∑ i ∈ Finset.range 3, A i, |x-y| ≤ r) ↔ 2 ≤ r := by
  rw [universal_sumset_cover_iff widths l 3 (fun i _ ↦ positive i) (sorted.monotoneOn _) hr]
  constructor
  · intro h; have H := h 2 (by decide); norm_num [widths, sum_range_succ] at H; linarith
  · intro h k hk; interval_cases k <;> norm_num [widths, sum_range_succ] <;> linarith

-- Three copies of {0,6} still have unscaled Hausdorff error 3; the hull has length 18.
example : hausdorffDist (Set.Icc 0 18) (∑ _i ∈ Finset.range 3, ({0, 6} : Set ℝ)) = 3 := by
  have h := hausdorffDist_repeated_sumset_extremizer (A := ({0,6} : Set ℝ))
    (by norm_num : (0 : ℝ) < 6) (by simp) (by simp) (by
      rintro x (rfl | hx); · norm_num
      rw [mem_singleton_iff.mp hx]; norm_num) 2
  norm_num at h ⊢; exact h.2

-- One additional point is enough for strict improvement at every multiplicity.
example (n : ℕ) : hausdorffDist (Set.Icc 0 (((n : ℝ) + 1) * 6))
    (∑ _i ∈ Finset.range (n+1), ({0,2,6} : Set ℝ)) < 3 := by
  have h := hausdorffDist_repeated_sumset_extremizer (A := ({0,2,6} : Set ℝ))
    (by norm_num : (0 : ℝ) < 6) (by simp) (by simp) (by
      rintro x (rfl | hx); · norm_num
      rcases mem_insert_iff.mp hx with rfl | he; · norm_num
      rw [mem_singleton_iff.mp he]; norm_num) n
  have hne : ({0,2,6} : Set ℝ) ≠ {0,6} := by
    intro he
    have ht : (2 : ℝ) ∈ ({0,2,6} : Set ℝ) := by simp
    rw [he] at ht; norm_num at ht
  exact lt_of_le_of_ne (by simpa only [show (6 : ℝ)/2 = 3 by norm_num] using h.1)
    (by simpa only [show (6 : ℝ)/2 = 3 by norm_num] using mt h.2.mp hne)

-- Empty families have the single subset sum zero, so zero radius already covers the hull.
example (w : ℕ → ℝ) : ∀ t ∈ Set.Icc 0 (∑ i ∈ Finset.range 0, w i),
    ∃ s ⊆ Finset.range 0, |t - ∑ i ∈ s, w i| ≤ 0 :=
  (subset_sum_cover_radius_iff w 0 (by simp) (by simp [MonotoneOn]) le_rfl).mpr (by simp)

end SumsetCoveringRadiusTest
