/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Measurement.Scales

/-! # Midpoint median of a finite real sample -/

@[expose] public noncomputable section

namespace Multiset

open MathlibExt.Probability.Statistics.Measurement

/-- For a multiset of `n > 0` reals, the average of its lower and upper sample medians:
`(x[⌊(n−1)/2⌋] + x[⌊n/2⌋])/2` in the sorted, zero-indexed sample, counting repetitions.
For the empty sample the value is defined to be zero. -/
def midpointMedian (s : Multiset ℝ) : ℝ :=
  match s.sort (· ≤ ·) with
  | [] => 0
  | a :: l => (lowerMedian (a :: l).get + upperMedian (a :: l).get) / 2

/-- For every finite real multiset, the midpoint median reads the two central entries of
its sorted list, with missing entries read as zero (both are missing for the empty list). -/
theorem midpointMedian_eq_sorted (s : Multiset ℝ) :
    let xs := s.sort (· ≤ ·)
    midpointMedian s = (xs[(xs.length - 1) / 2]?.getD 0 + xs[xs.length / 2]?.getD 0) / 2 := by
  have h := s.pairwise_sort (· ≤ ·)
  unfold midpointMedian
  cases he : s.sort (· ≤ ·) with
  | nil => simp
  | cons a l =>
    rw [he] at h
    have hm : Monotone (a :: l).get := fun i j hij => h.rel_get_of_le hij
    simp [lowerMedian, upperMedian, orderStatistic, Tuple.sort_eq_refl_iff_monotone.mpr hm,
      List.getElem?_eq_getElem (by simp; omega : l.length / 2 < (a :: l).length),
      List.getElem?_eq_getElem (by simp; omega : (l.length + 1) / 2 < (a :: l).length)]

/-- If every observation in `s` is nonnegative, then its midpoint median is nonnegative,
including when `s` is empty. -/
theorem midpointMedian_nonneg {s : Multiset ℝ} (h : ∀ x ∈ s, 0 ≤ x) : 0 ≤ midpointMedian s := by
  have hm (n : ℕ) : 0 ≤ (s.sort (· ≤ ·))[n]?.getD 0 := by
    by_cases hn : n < (s.sort (· ≤ ·)).length
    · rw [List.getElem?_eq_getElem hn]
      exact h _ ((Multiset.mem_sort _).mp (List.getElem_mem hn))
    · simp [List.getElem?_eq_none (by omega : (s.sort (· ≤ ·)).length ≤ n)]
  rw [midpointMedian_eq_sorted]
  exact div_nonneg (add_nonneg (hm _) (hm _)) (by norm_num)

end Multiset
