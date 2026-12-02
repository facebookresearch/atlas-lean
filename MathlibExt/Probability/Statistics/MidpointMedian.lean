/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Measurement.Scales

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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

/-- Multiplying every observation by `c ≥ 0` multiplies the midpoint median by `c`. -/
private theorem midpointMedian_map_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (s : Multiset ℝ) :
    (s.map (c * ·)).midpointMedian = c * s.midpointMedian := by
  rcases hc.eq_or_lt with rfl | hc
  · have h (n : ℕ) : ((s.map (0 * ·)).sort (· ≤ ·))[n]?.getD 0 = 0 := by
      by_cases hn : n < ((s.map (0 * ·)).sort (· ≤ ·)).length
      · rw [List.getElem?_eq_getElem hn, Option.getD_some]
        obtain ⟨x, -, hx⟩ := Multiset.mem_map.1 ((Multiset.mem_sort _).1 (List.getElem_mem hn))
        rw [← hx, zero_mul]
      · rw [List.getElem?_eq_none (not_lt.1 hn), Option.getD_none]
    simp only [midpointMedian_eq_sorted, h]
    norm_num
  · have hsort : (s.sort (· ≤ ·)).map (c * ·) = (s.map (c * ·)).sort (· ≤ ·) :=
      Multiset.map_sort _ _ _ _ fun a _ b _ => (mul_le_mul_iff_of_pos_left hc).symm
    have hget (o : Option ℝ) : (o.map (c * ·)).getD 0 = c * o.getD 0 := by
      cases o <;> simp
    simp only [midpointMedian_eq_sorted, ← hsort, List.length_map, List.getElem?_map, hget]
    ring

/-- **The midpoint median is odd.** For every finite real multiset `s`, negating every
observation negates the midpoint median: `midpointMedian (s.map (- ·)) = - midpointMedian s`,
including when `s` is empty. -/
theorem midpointMedian_map_neg (s : Multiset ℝ) :
    (s.map (- ·)).midpointMedian = - s.midpointMedian := by
  have hsort : (s.map (- ·)).sort (· ≤ ·) = ((s.sort (· ≤ ·)).map (- ·)).reverse := by
    refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) ((s.map (- ·)).pairwise_sort _) ?_ ?_
    · rw [List.pairwise_reverse, List.pairwise_map]
      exact (s.pairwise_sort _).imp fun h => neg_le_neg h
    · rw [← Multiset.coe_eq_coe, Multiset.sort_eq, Multiset.coe_reverse, ← Multiset.map_coe,
        Multiset.sort_eq]
  have hget (o : Option ℝ) : (o.map (- ·)).getD 0 = - o.getD 0 := by
    cases o <;> simp
  simp only [midpointMedian_eq_sorted]
  rw [hsort]
  set xs := s.sort (· ≤ ·) with hxs
  rcases Nat.eq_zero_or_pos xs.length with h0 | hpos
  · simp [List.length_eq_zero_iff.1 h0]
  · simp only [List.length_reverse, List.length_map]
    rw [List.getElem?_reverse (by simp only [List.length_map]; omega),
      List.getElem?_reverse (by simp only [List.length_map]; omega)]
    simp only [List.length_map, List.getElem?_map, hget]
    have e1 : xs.length - 1 - (xs.length - 1) / 2 = xs.length / 2 := by omega
    have e2 : xs.length - 1 - xs.length / 2 = (xs.length - 1) / 2 := by omega
    rw [e1, e2]
    ring

/-- **The midpoint median is homogeneous.** For every finite real multiset `s` and every real
`c`, multiplying every observation by `c` multiplies the midpoint median by `c`:
`midpointMedian (s.map (c * ·)) = c * midpointMedian s`, including when `s` is empty. For
`c < 0` the order of the observations is reversed, and the two middle values swap. -/
theorem midpointMedian_map_mul (c : ℝ) (s : Multiset ℝ) :
    (s.map (c * ·)).midpointMedian = c * s.midpointMedian := by
  rcases le_or_gt 0 c with hc | hc
  · exact midpointMedian_map_mul_of_nonneg hc s
  · have hmap : s.map (c * ·) = (s.map ((-c) * ·)).map (- ·) := by
      rw [Multiset.map_map]
      congr 1
      funext x
      simp only [Function.comp_apply]
      ring
    rw [hmap, midpointMedian_map_neg, midpointMedian_map_mul_of_nonneg (by linarith)]
    ring

/-- **The midpoint median lies between two levels that split the sample.** Let `s` be a finite
real multiset of size `n` and let `a, b` be reals. If fewer than half of the observations are at
most `a` (`2 · #{x ∈ s | x ≤ a} < n`) and more than half are at most `b`
(`n < 2 · #{x ∈ s | x ≤ b}`), counting repetitions, then `a < midpointMedian s ≤ b`. -/
theorem midpointMedian_mem_Ioc {s : Multiset ℝ} {a b : ℝ}
    (ha : 2 * (s.filter (· ≤ a)).card < Multiset.card s)
    (hb : Multiset.card s < 2 * (s.filter (· ≤ b)).card) :
    midpointMedian s ∈ Set.Ioc a b := by
  set xs := s.sort (· ≤ ·) with hxs
  have hsorted : xs.Pairwise (· ≤ ·) := s.pairwise_sort (· ≤ ·)
  have hlen : xs.length = Multiset.card s := Multiset.length_sort _
  -- Counting in the multiset is counting in its sorted list.
  have hcount (p : ℝ → Prop) [DecidablePred p] : (s.filter p).card = xs.countP p := by
    conv_lhs => rw [← Multiset.sort_eq s (· ≤ ·)]
    rw [← hxs, Multiset.filter_coe, Multiset.coe_card, List.countP_eq_length_filter]
  rw [hcount] at ha hb
  rw [← hlen] at ha hb
  have hn : 0 < xs.length := by omega
  -- Every entry from index `j` on is at least the entry at `j`.
  have hge {i j : ℕ} (hij : i ≤ j) (hj : j < xs.length) :
      xs[i]'(lt_of_le_of_lt hij hj) ≤ xs[j] :=
    hsorted.rel_get_of_le (a := ⟨i, lt_of_le_of_lt hij hj⟩) (b := ⟨j, hj⟩) hij
  -- The upper median is at most `b`: otherwise at most `⌊n/2⌋` entries would be at most `b`.
  have hup : xs[xs.length / 2]'(by omega) ≤ b := by
    by_contra hlt
    push Not at hlt
    have hdrop : (xs.drop (xs.length / 2)).countP (· ≤ b) = 0 := by
      rw [List.countP_eq_zero]
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      rw [List.getElem_drop]
      have hk' : xs.length / 2 + k < xs.length := by
        rw [List.length_drop] at hk
        omega
      simpa using hlt.trans_le (hge (by omega) hk')
    have htake := List.countP_le_length (p := (· ≤ b)) (l := xs.take (xs.length / 2))
    rw [List.length_take] at htake
    have := List.take_append_drop (xs.length / 2) xs
    rw [← this, List.countP_append, hdrop] at hb
    rw [List.length_append, List.length_take, List.length_drop] at hb
    omega
  -- The lower median exceeds `a`: otherwise at least `⌈n/2⌉` entries would be at most `a`.
  have hlow : a < xs[(xs.length - 1) / 2]'(by omega) := by
    by_contra hle
    push Not at hle
    have htake : (xs.take ((xs.length - 1) / 2 + 1)).countP (· ≤ a) =
        (xs.take ((xs.length - 1) / 2 + 1)).length := by
      rw [List.countP_eq_length]
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      rw [List.getElem_take]
      have hk' : k ≤ (xs.length - 1) / 2 := by
        rw [List.length_take] at hk
        omega
      simpa using (hge hk' (by omega)).trans hle
    have := List.take_append_drop ((xs.length - 1) / 2 + 1) xs
    rw [← this, List.countP_append, htake] at ha
    rw [List.length_append, List.length_take, List.length_drop] at ha
    have hmin : min ((xs.length - 1) / 2 + 1) xs.length = (xs.length - 1) / 2 + 1 := by omega
    rw [hmin] at ha
    omega
  have hmono : xs[(xs.length - 1) / 2]'(by omega) ≤ xs[xs.length / 2]'(by omega) :=
    hge (by omega) (by omega)
  rw [midpointMedian_eq_sorted, ← hxs, List.getElem?_eq_getElem (by omega),
    List.getElem?_eq_getElem (by omega), Option.getD_some, Option.getD_some]
  constructor <;> linarith

/-- **A sample that is mostly positive has a positive midpoint median.** If fewer than half of
the observations of the finite real multiset `s` are at most `0` (`2 · #{x ∈ s | x ≤ 0} < n`
for the size `n` of `s`, counting repetitions), in particular if `s` is nonempty and all its
observations are positive, then the midpoint median of `s` is positive. -/
theorem midpointMedian_pos {s : Multiset ℝ}
    (h : 2 * (s.filter (· ≤ 0)).card < Multiset.card s) : 0 < midpointMedian s := by
  have hne : s ≠ 0 := by
    rintro rfl
    simp at h
  obtain ⟨b, hb, hmax⟩ := s.toFinset.exists_max_image id (Multiset.toFinset_nonempty.2 hne)
  have hall : s.filter (· ≤ b) = s :=
    Multiset.filter_eq_self.2 fun x hx => hmax x (Multiset.mem_toFinset.2 hx)
  have hcard : 0 < Multiset.card s := Multiset.card_pos.2 hne
  exact (midpointMedian_mem_Ioc h (by rw [hall]; omega)).1

end Multiset
