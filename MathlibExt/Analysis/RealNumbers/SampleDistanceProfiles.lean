/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Measurement.Scales
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform comparison of sample distance profiles

Each order statistic is a breakpoint of the sum of distances to the sample. On the piece
with exactly $k$ observations to the left, the slope depends only on $k$ and the sample
size. Comparing the intercepts of pieces of the same slope gives an exact uniform test,
even when the two pieces occur on disjoint intervals.
-/

public section

open Finset Set MathlibExt.Probability.Statistics.Measurement

namespace Real

variable {n : ℕ}

private abbrev prof (x : Fin n → ℝ) (t : ℝ) := ∑ i, |x i - t|
private abbrev line (x : Fin n → ℝ) (k : ℕ) (t : ℝ) :=
  ∑ i, if i.val < k then t - x i else x i - t
private abbrev delta (x y : Fin n → ℝ) (k : ℕ) :=
  ∑ i, if i.val < k then y i - x i else x i - y i

private lemma shift (x y : Fin n → ℝ) (k : ℕ) (t : ℝ) : line x k t - line y k t = delta x y k := by
  unfold line delta; rw [← sum_sub_distrib]
  apply sum_congr rfl; intro i _; split_ifs <;> ring

private lemma minor (x : Fin n → ℝ) (k : ℕ) (t : ℝ) : line x k t ≤ prof x t := by
  apply sum_le_sum; intro i _; split_ifs
  · linarith only [neg_le_abs (x i - t)]
  · exact le_abs_self _

private lemma active {x : Fin n → ℝ} {k : ℕ} {t : ℝ}
    (h₁ : ∀ i : Fin n, i.val < k → x i ≤ t) (h₂ : ∀ i : Fin n, k ≤ i.val → t ≤ x i) :
    line x k t = prof x t := by
  apply sum_congr rfl; intro i _; split_ifs with h
  · rw [abs_of_nonpos (sub_nonpos.mpr (h₁ i h))]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr (h₂ i (le_of_not_gt h)))]

private lemma rank_at {x : Fin n → ℝ} (hx : Monotone x) (t : ℝ) :
    ∃ k ≤ n, line x k t = prof x t := by
  let S := univ.filter (fun i ↦ t < x i)
  by_cases hS : S.Nonempty
  · let a := S.min' hS
    refine ⟨a.val, a.isLt.le, active (fun i hi ↦ ?_) (fun i hi ↦ ?_)⟩
    · by_contra! h
      have hle : a ≤ i := S.min'_le i (mem_filter.mpr ⟨mem_univ _, h⟩)
      exact (not_le_of_gt hi) hle
    · have ht := (mem_filter.mp (S.min'_mem hS)).2.le
      exact ht.trans (hx hi)
  · refine ⟨n, le_rfl, active (fun i _ ↦ ?_) (fun i hi ↦ (not_le_of_gt i.isLt hi).elim)⟩
    by_contra! h; exact hS ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩⟩

private lemma knot_at {x : Fin n → ℝ} (hx : Monotone x) {k : ℕ} (hk : k ≤ n) :
    ∃ t, (t ∈ range x ∨ n = 0) ∧ line x k t = prof x t := by
  by_cases h : k < n
  · let j : Fin n := ⟨k,h⟩
    exact ⟨x j, Or.inl (mem_range_self j),
      active (fun i hi ↦ hx (show i ≤ j from hi.le)) (fun i hi ↦ hx hi)⟩
  · have he : k = n := by omega
    subst k
    cases n with
    | zero => exact ⟨0, Or.inr rfl, by simp [line, prof]⟩
    | succ n =>
      let j := Fin.last n
      exact ⟨x j, Or.inl (mem_range_self j), active (fun i _ ↦ hx (Fin.le_last i))
        (fun i hi ↦ (not_le_of_gt i.isLt hi).elim)⟩

private lemma delta_at_knots {x y : Fin n → ℝ} (hx : Monotone x) (hy : Monotone y)
    {k : ℕ} (hk : k ≤ n) : ∃ t, (t ∈ range x ∪ range y ∨ n = 0) ∧
      |delta x y k| ≤ |prof x t - prof y t| := by
  rcases le_total 0 (delta x y k) with hd | hd
  · obtain ⟨t,ht,H⟩ := knot_at hy hk
    refine ⟨t, ht.imp (fun h ↦ Or.inr h) id, ?_⟩
    rw [abs_of_nonneg hd, ← shift x y k t, H]
    exact (sub_le_sub_right (minor x k t) _).trans (le_abs_self _)
  · obtain ⟨t,ht,H⟩ := knot_at hx hk
    refine ⟨t, ht.imp (fun h ↦ Or.inl h) id, ?_⟩
    rw [abs_of_nonpos hd, ← shift x y k t, H]
    linarith only [minor y k t, neg_le_abs (prof x t - prof y t)]

private lemma criterion {x y : Fin n → ℝ} (hx : Monotone x) (hy : Monotone y) {r : ℝ} :
    (∀ t, |prof x t - prof y t| ≤ r) ↔ ∀ k ≤ n, |delta x y k| ≤ r := by
  constructor
  · intro h k hk; obtain ⟨t, _, ht⟩ := delta_at_knots hx hy hk; exact ht.trans (h t)
  · intro h t
    obtain ⟨i, hi, hx'⟩ := rank_at hx t
    obtain ⟨j, hj, hy'⟩ := rank_at hy t
    have h₁ := (abs_le.mp (h i hi)).2
    have h₂ := (abs_le.mp (h j hj)).1
    rw [← shift x y i t, hx'] at h₁
    rw [← shift x y j t, hy'] at h₂
    exact abs_le.mpr ⟨by linarith only [h₂, minor x j t], by linarith only [h₁, minor y i t]⟩

private lemma sorted_prof (x : Fin n → ℝ) (t : ℝ) : prof (orderStatistic x) t = prof x t :=
  (Tuple.sort x).bijective.sum_comp (fun i ↦ |x i - t|)

/-- **Exact uniform distance test for two sample distance profiles.**
Let $a_i,b_i$ be the order statistics of two real samples $x,y$ of size $n$, indexed from
zero. Their profiles $P_x(t)=\sum_i|x_i-t|$ and $P_y$ satisfy $|P_x(t)-P_y(t)|\le r$
for every real $t$ exactly when, for every $0\le k\le n$,
$$\left|\sum_{i<k}(b_i-a_i)+\sum_{k\le i<n}(a_i-b_i)\right|\le r.$$
Repeated observations count separately.

Source: proved here. -/
theorem sample_distance_profile_bound_iff (x y : Fin n → ℝ) (r : ℝ) :
    (∀ t : ℝ, |(∑ i, |x i - t|) - (∑ i, |y i - t|)| ≤ r) ↔ ∀ k ≤ n,
      |∑ i, if i.val < k then orderStatistic y i - orderStatistic x i
        else orderStatistic x i - orderStatistic y i| ≤ r := by
  simpa only [prof, sorted_prof] using
    (criterion (r := r) (monotone_orderStatistic x) (monotone_orderStatistic y))

/-- **Maximum discrepancy between two distance profiles occurs at an observation.**
For two nonempty real samples of equal size, one of the observations in their union
maximizes the absolute difference between their sums of distances to a real parameter.

Source: proved here. -/
theorem exists_observation_max_sample_distance_profile (x y : Fin (n + 1) → ℝ) :
    ∃ t ∈ range x ∪ range y, ∀ s : ℝ,
      |(∑ i, |x i - s|) - (∑ i, |y i - s|)| ≤ |(∑ i, |x i - t|) - (∑ i, |y i - t|)| := by
  let a := orderStatistic x
  let b := orderStatistic y
  obtain ⟨k,hk,hmax⟩ := (Finset.range (n+2)).exists_max_image (fun k ↦ |delta a b k|)
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨t,ht,hk'⟩ := delta_at_knots (monotone_orderStatistic x) (monotone_orderStatistic y)
    (k := k) (by have := Finset.mem_range.mp hk; omega)
  have ht' : t ∈ Set.range x ∪ Set.range y := by
    rcases ht with (⟨i,rfl⟩ | ⟨i,rfl⟩) | h
    · exact Or.inl (mem_range_self (Tuple.sort x i))
    · exact Or.inr (mem_range_self (Tuple.sort y i))
    · omega
  refine ⟨t, ht', (sample_distance_profile_bound_iff x y _).mpr (fun j hj ↦ ?_)⟩
  exact (hmax j (Finset.mem_range.mpr (by omega))).trans (by simpa only [sorted_prof] using hk')

private lemma delta_step (x y : Fin n → ℝ) (j : Fin n) :
    delta x y (j.val+1) - delta x y j.val = 2 * (y j - x j) := by
  unfold delta; rw [← sum_sub_distrib]
  calc _ = ∑ i : Fin n, if i = j then 2 * (y i - x i) else 0 := by
        apply sum_congr rfl; intro i _
        by_cases h : i = j
        · subst i; simp; ring
        · have h' : i.val ≠ j.val := fun he ↦ h (Fin.ext he)
          have hh : i.val < j.val + 1 ↔ i.val < j.val := by omega
          simp [h, hh]
    _ = _ := by simp

/-- **Uniform profile error bounds every order statistic with coefficient one.**
If the sums of distances for two samples of the same size differ by at most $r$ everywhere
on the real line, then corresponding entries of the sorted samples differ by at most $r$.
In particular, equality of the profiles determines all observations with multiplicity.

Source: proved here. -/
theorem orderStatistic_error_le_of_sample_distance_profile {x y : Fin n → ℝ} {r : ℝ}
    (h : ∀ t : ℝ, |(∑ i, |x i - t|) - (∑ i, |y i - t|)| ≤ r) (j : Fin n) :
    |orderStatistic x j - orderStatistic y j| ≤ r := by
  have H := (sample_distance_profile_bound_iff x y r).mp h
  have H₁ := abs_le.mp (H j.val j.isLt.le)
  have H₂ := abs_le.mp (H (j.val + 1) j.isLt)
  have hs := delta_step (orderStatistic x) (orderStatistic y) j
  exact abs_le.mpr ⟨by linarith only [H₁.1,H₂.2,hs], by linarith only [H₁.2,H₂.1,hs]⟩

/-- **Agreement of the distance profiles on the observed values determines a relabeling.**
Two real samples of the same size differ only by a permutation of their indices if and
only if their sums of distances agree at every value appearing in either sample. In
particular, the comparison preserves multiplicities and does not need any evaluations
outside the observed values.

Source: proved here. -/
theorem exists_relabel_iff_sample_distance_on_observations (x y : Fin n → ℝ) :
    (∃ e : Equiv.Perm (Fin n), ∀ i, x i = y (e i)) ↔
      ∀ t ∈ Set.range x ∪ Set.range y, (∑ i, |x i - t|) = ∑ i, |y i - t| := by
  constructor
  · rintro ⟨e, he⟩ t _
    simpa only [he] using e.bijective.sum_comp (fun i ↦ |y i - t|)
  · intro h
    cases n with
    | zero => exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
    | succ n =>
      obtain ⟨t, ht, H⟩ := exists_observation_max_sample_distance_profile x y
      rw [h t ht, sub_self, abs_zero] at H
      have hs (i) := abs_nonpos_iff.mp (orderStatistic_error_le_of_sample_distance_profile H i)
      refine ⟨(Tuple.sort x).symm.trans (Tuple.sort y), fun i ↦ ?_⟩
      simpa [orderStatistic] using sub_eq_zero.mp (hs ((Tuple.sort x).symm i))

end Real
