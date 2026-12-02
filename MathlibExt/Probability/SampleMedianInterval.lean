/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Interval.Set.Defs
public import MathlibExt.Probability.Statistics.Measurement.Scales

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith

/-! # The median interval minimizes sample absolute deviation -/

open Finset

namespace MetaMathlibExt

private theorem pairLoss_eq {a b t : ℝ} (ha : a ≤ t) (hb : t ≤ b) :
    |a - t| + |b - t| = b - a := by
  rw [abs_of_nonpos (sub_nonpos.mpr ha), abs_of_nonneg (sub_nonneg.mpr hb)]
  linarith

private theorem pairLoss_le (a b t : ℝ) :
    b - a ≤ |a - t| + |b - t| := by
  linarith [neg_le_abs (a - t), le_abs_self (b - t)]

private theorem pairLoss_lt {a b t : ℝ} (hab : a ≤ b) (ht : t < a ∨ b < t) :
    b - a < |a - t| + |b - t| := by
  rcases ht with ht | ht
  · rw [abs_of_nonneg (sub_nonneg.mpr ht.le),
      abs_of_nonneg (sub_nonneg.mpr (ht.le.trans hab))]
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr (hab.trans ht.le)), abs_of_nonpos (sub_nonpos.mpr ht.le)]
    linarith

private theorem sorted_minimizes_iff {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : Monotone x)
    (m : ℝ) :
    (∀ t : ℝ, (∑ i, |x i - m|) ≤ ∑ i, |x i - t|) ↔
      x ⟨n / 2, by omega⟩ ≤ m ∧ m ≤ x (Fin.rev ⟨n / 2, by omega⟩) := by
  let a : Fin (n + 1) := ⟨n / 2, by omega⟩
  let loss (t : ℝ) : ℝ := ∑ i, |x i - t|
  let pair (t : ℝ) (i : Fin (n + 1)) : ℝ := |x i - t| + |x i.rev - t|
  have ha_le : a ≤ a.rev := by
    change n / 2 ≤ a.rev.val
    rw [Fin.val_rev]
    change n / 2 ≤ n + 1 - (n / 2 + 1)
    omega
  have hnext (i : Fin (n + 1)) (hi : ¬ i ≤ a) : a.rev ≤ i := by
    have hi' : n / 2 < i.val := lt_of_not_ge hi
    change a.rev.val ≤ i.val
    rw [Fin.val_rev]
    change n + 1 - (n / 2 + 1) ≤ i.val
    omega
  have hsum (t : ℝ) : (∑ i, pair t i) = loss t + loss t := by
    dsimp only [pair, loss]
    rw [sum_add_distrib, Fin.rev_bijective.sum_comp (fun i => |x i - t|)]
  have hpair {s : ℝ} (hlo : x a ≤ s) (hhi : s ≤ x a.rev) (t : ℝ) (i : Fin (n + 1)) :
      pair s i ≤ pair t i := by
    by_cases hi : i ≤ a
    · have hr : a.rev ≤ i.rev := Fin.rev_le_rev.mpr hi
      change |x i - s| + |x i.rev - s| ≤ |x i - t| + |x i.rev - t|
      rw [pairLoss_eq ((hx hi).trans hlo) (hhi.trans (hx hr))]
      exact pairLoss_le _ _ _
    · have hj := hnext i hi
      have hr : i.rev ≤ a := by simpa only [Fin.rev_rev] using (Fin.rev_le_rev.mpr hj)
      change |x i - s| + |x i.rev - s| ≤ |x i - t| + |x i.rev - t|
      rw [add_comm |x i - s|, pairLoss_eq ((hx hr).trans hlo) (hhi.trans (hx hj)),
        add_comm |x i - t|]
      exact pairLoss_le _ _ _
  change (∀ t : ℝ, loss m ≤ loss t) ↔ x a ≤ m ∧ m ≤ x a.rev
  constructor
  · intro hmin
    by_contra h
    have hout : m < x a ∨ x a.rev < m := by
      rcases not_and_or.mp h with h | h
      · exact Or.inl (lt_of_not_ge h)
      · exact Or.inr (lt_of_not_ge h)
    have hstrict : pair (x a) a < pair m a := by
      change |x a - x a| + |x a.rev - x a| < |x a - m| + |x a.rev - m|
      rw [pairLoss_eq le_rfl (hx ha_le)]
      exact pairLoss_lt (hx ha_le) hout
    have htotal := sum_lt_sum (s := univ) (fun i _ => hpair le_rfl (hx ha_le) m i)
      ⟨a, mem_univ _, hstrict⟩
    rw [hsum, hsum] at htotal
    linarith [hmin (x a)]
  · rintro ⟨hlo, hhi⟩ t
    have htotal := sum_le_sum (s := univ) (fun i _ => hpair hlo hhi t i)
    rw [hsum, hsum] at htotal
    linarith

@[expose] public section

open MathlibExt.Probability.Statistics.Measurement in
/-- **Absolute-deviation minimizers of a sample are the median interval.** For any nonempty
sample `x` of `n + 1` real observations, in any order and counted with multiplicities, a real
number `m` minimizes the sum of absolute deviations if and only if it lies in the closed
interval from `lowerMedian x` to `upperMedian x`. These endpoints are the order statistics
at zero-based indices `n / 2` and `(n + 1) / 2`. For odd sample sizes, or when the middle
observations agree, the interval is a single point. For an empty sample the sum is identically
zero, so every real number minimizes it; that case has no median interval. -/
theorem forall_sum_abs_sub_le_iff_mem_median_interval {n : ℕ} (x : Fin (n + 1) → ℝ) (m : ℝ) :
    (∀ t : ℝ, (∑ i, |x i - m|) ≤ ∑ i, |x i - t|) ↔
      m ∈ Set.Icc (lowerMedian x) (upperMedian x) := by
  have hsum (t : ℝ) : (∑ i, |orderStatistic x i - t|) = ∑ i, |x i - t| :=
    (Tuple.sort x).bijective.sum_comp (fun i => |x i - t|)
  have hupper : Fin.rev (⟨n / 2, by omega⟩ : Fin (n + 1)) = ⟨(n + 1) / 2, by omega⟩ := by
    apply Fin.ext
    simp only [Fin.val_rev]
    omega
  simpa only [hsum, hupper, lowerMedian, upperMedian, Set.mem_Icc] using
    sorted_minimizes_iff (monotone_orderStatistic x) m

end

end MetaMathlibExt
