/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Group.Pointwise
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith

/-!
# Sharp covering radii for sums of bounded real sets with attained endpoints

Adding one more two-point summand gives two translated copies of the preceding sumset.
Their thickened hull intervals meet when the new width is at most the preceding total width
plus twice the covering radius. After sorting the widths, every violation leaves an actual
gap: a subset sum either uses a width at least this large or uses only earlier widths.
-/

public section

open Set Finset Metric
open scoped Pointwise

namespace Real

private abbrev prefSum (w : ℕ → ℝ) (k : ℕ) := ∑ i ∈ Finset.range k, w i

private lemma cover_aux (w : ℕ → ℝ) (n : ℕ) {r : ℝ}
    (hc : ∀ k < n, w k ≤ prefSum w k + 2 * r) (t : ℝ) (hl : -r ≤ t) (hu : t ≤ prefSum w n + r) :
    ∃ s ⊆ Finset.range n, |t - ∑ i ∈ s, w i| ≤ r := by
  induction n generalizing t with
  | zero => exact ⟨∅, by simp, by simpa [prefSum, abs_le] using And.intro hl hu⟩
  | succ n ih =>
    have H := ih (fun k hk ↦ hc k (by omega))
    have hsub : Finset.range n ⊆ Finset.range (n+1) := range_mono (Nat.le_succ _)
    by_cases h : t ≤ prefSum w n + r
    · obtain ⟨s, hs, hb⟩ := H t hl h
      exact ⟨s, hs.trans hsub, hb⟩
    · have hgap := hc n (Nat.lt_succ_self _)
      rw [prefSum, sum_range_succ] at hu
      obtain ⟨s, hs, hb⟩ := H (t - w n) (by linarith) (by dsimp [prefSum]; linarith)
      have hn : n ∉ s := fun hn ↦ (Nat.lt_irrefl n) (Finset.mem_range.mp (hs hn))
      refine ⟨insert n s, insert_subset_iff.mpr
        ⟨Finset.mem_range.mpr (by omega), hs.trans hsub⟩, ?_⟩
      rwa [sum_insert hn, ← sub_sub]

private lemma split_subsum (w : ℕ → ℝ) {n k : ℕ} (hk : k < n) (hw : ∀ i < n, 0 ≤ w i)
    (hm : MonotoneOn w (Set.Iio n)) (s : Finset ℕ) (hs : s ⊆ Finset.range n) :
    (∑ i ∈ s, w i) ≤ prefSum w k ∨ w k ≤ ∑ i ∈ s, w i := by
  by_cases h : s ⊆ Finset.range k
  · exact Or.inl (sum_le_sum_of_subset_of_nonneg h (fun i hi _ ↦ hw i ((mem_range.mp hi).trans hk)))
  · obtain ⟨j, hj, hj'⟩ := Finset.not_subset.mp h
    have hjn := Finset.mem_range.mp (hs hj)
    exact Or.inr ((hm hk hjn (Nat.le_of_not_gt (mt Finset.mem_range.mpr hj'))).trans
      (single_le_sum (fun i hi ↦ hw i (Finset.mem_range.mp (hs hi))) hj))

/-- **When endpoint subset sums cover their hull to a given radius.**
Let $0\le w_0\le\cdots\le w_{n-1}$ and $r\ge0$. Every point from zero to the total
weight is within $r$ of a subset sum if and only if each $w_k$ is at most the sum of
the preceding weights plus $2r$. Equal weights at different indices may be chosen
independently.

Source: proved here. -/
theorem subset_sum_cover_radius_iff (w : ℕ → ℝ) (n : ℕ) (hw : ∀ i < n, 0 ≤ w i)
    (hm : MonotoneOn w (Set.Iio n)) {r : ℝ} (hr : 0 ≤ r) :
    (∀ t ∈ Set.Icc 0 (∑ i ∈ Finset.range n, w i),
      ∃ s ⊆ Finset.range n, |t - ∑ i ∈ s, w i| ≤ r) ↔
      ∀ k < n, w k ≤ (∑ i ∈ Finset.range k, w i) + 2 * r := by
  constructor
  · intro H k hk
    have hp : 0 ≤ prefSum w k := sum_nonneg fun i hi ↦ hw i ((mem_range.mp hi).trans hk)
    have hpt : prefSum w k ≤ prefSum w n := sum_le_sum_of_subset_of_nonneg (range_mono hk.le)
      (fun i hi _ ↦ hw i (mem_range.mp hi))
    have hwt : w k ≤ prefSum w n := single_le_sum (fun i hi ↦ hw i (mem_range.mp hi))
      (Finset.mem_range.mpr hk)
    let t := (prefSum w k + w k) / 2
    obtain ⟨s, hs, hb⟩ := H t (show t ∈ Set.Icc 0 (prefSum w n) from
      ⟨by dsimp [t]; linarith [hw k hk], by dsimp [t]; linarith⟩)
    rw [abs_le] at hb; dsimp only [t] at hb
    rcases split_subsum w hk hw hm s hs with he | he <;> change w k ≤ prefSum w k + _ <;> linarith
  · intro H t ht; exact cover_aux w n H t (by linarith [ht.1]) (by linarith [ht.2])

private lemma sum_of_endpoints {w l : ℕ → ℝ} {n : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range n)
    (A : ℕ → Set ℝ) (ha : ∀ i < n, l i ∈ A i ∧ l i + w i ∈ A i) :
    prefSum l n + ∑ i ∈ s, w i ∈ ∑ i ∈ Finset.range n, A i := by
  classical
  apply (Set.mem_finsetSum ..).mpr
  refine ⟨fun i ↦ l i + if i ∈ s then w i else 0, fun {i} hi ↦ ?_, ?_⟩
  · change l i + (if i ∈ s then w i else 0) ∈ A i
    by_cases h : i ∈ s
    · simpa only [ite_eq_left h] using (ha i (Finset.mem_range.mp hi)).2
    · simpa only [ite_eq_right h, add_zero] using (ha i (Finset.mem_range.mp hi)).1
  · rw [sum_add_distrib, sum_ite_mem, Finset.inter_eq_right.mpr hs]

private lemma endpoint_subset {w : ℕ → ℝ} {n : ℕ} {y : ℝ}
    (hy : y ∈ ∑ i ∈ Finset.range n, ({0, w i} : Set ℝ)) :
    ∃ s ⊆ Finset.range n, (∑ i ∈ s, w i) = y := by
  classical
  obtain ⟨f, hf, he⟩ := (Set.mem_finsetSum ..).mp hy
  let s := (Finset.range n).filter (fun i ↦ f i ≠ 0)
  refine ⟨s, filter_subset .., ?_⟩
  rw [← he, show (∑ i ∈ s, w i) = ∑ i ∈ s, f i from sum_congr rfl (fun i hi ↦ by
    have h := hf (mem_filter.mp hi).1
    exact ((mem_insert_iff.mp h).resolve_left (mem_filter.mp hi).2).symm)]
  exact sum_subset (filter_subset ..) (fun i hi h ↦ by simpa [s, hi] using h)

/-- **Exact uniform covering test for Minkowski sums with fixed attained endpoints.**
Fix lower endpoints $l_i$, sorted nonnegative widths $w_i$ ($i<n$), and $r\ge0$.
The following are equivalent:
* For every family $A_i\subseteq[l_i,l_i+w_i]$ containing both endpoints, each point of
  $[\sum_i l_i,\sum_i(l_i+w_i)]$ lies within $r$ of a sum with one term from each $A_i$.
* Every width satisfies $w_k\le 2r+\sum_{i<k}w_i$.

Source: proved here. -/
theorem universal_sumset_cover_iff (w l : ℕ → ℝ) (n : ℕ) (hw : ∀ i < n, 0 ≤ w i)
    (hm : MonotoneOn w (Set.Iio n)) {r : ℝ} (hr : 0 ≤ r) :
    (∀ A : ℕ → Set ℝ, (∀ i < n, (l i ∈ A i ∧ l i + w i ∈ A i) ∧ A i ⊆ Set.Icc (l i) (l i + w i)) →
      ∀ x ∈ Set.Icc (∑ i ∈ Finset.range n, l i) (∑ i ∈ Finset.range n, (l i + w i)),
        ∃ y ∈ ∑ i ∈ Finset.range n, A i, |x-y| ≤ r) ↔
      ∀ k < n, w k ≤ (∑ i ∈ Finset.range k, w i) + 2 * r := by
  rw [← subset_sum_cover_radius_iff w n hw hm hr]
  constructor
  · intro H t ht
    let A (i : ℕ) : Set ℝ := {l i, l i + w i}
    have ha (i : ℕ) (hi : i < n) : (l i ∈ A i ∧ l i + w i ∈ A i) ∧
        A i ⊆ Set.Icc (l i) (l i + w i) := by
      refine ⟨⟨mem_insert .., mem_insert_of_mem _ (mem_singleton _)⟩, ?_⟩
      rintro x (rfl | hx)
      · exact ⟨le_rfl, le_add_of_nonneg_right (hw i hi)⟩
      · rw [mem_singleton_iff.mp hx]; exact ⟨le_add_of_nonneg_right (hw i hi), le_rfl⟩
    obtain ⟨y, hy, hb⟩ := H A ha (prefSum l n + t) (by rw [sum_add_distrib]; exact
      ⟨le_add_of_nonneg_right ht.1, add_le_add_right ht.2 _⟩)
    obtain ⟨f, hf, he⟩ := (Set.mem_finsetSum ..).mp hy
    have hy' : y - prefSum l n ∈ ∑ i ∈ Finset.range n, ({0, w i} : Set ℝ) := by
      apply (Set.mem_finsetSum ..).mpr; refine ⟨fun i ↦ f i - l i, fun {i} hi ↦ ?_, ?_⟩
      · change f i - l i ∈ ({0, w i} : Set ℝ)
        have hh : f i ∈ ({l i, l i + w i} : Set ℝ) := hf hi
        rcases mem_insert_iff.mp hh with hz | hw'
        · rw [hz, sub_self]; exact mem_insert ..
        · rw [mem_singleton_iff.mp hw', add_sub_cancel_left]
          exact mem_insert_of_mem _ (mem_singleton _ )
      · rw [sum_sub_distrib, he]
    obtain ⟨s, hs, he'⟩ := endpoint_subset hy'
    refine ⟨s, hs, ?_⟩; rw [he', show t - (y - prefSum l n) = prefSum l n + t - y by ring]; exact hb
  · intro h A hA x hx
    rw [sum_add_distrib] at hx
    obtain ⟨s, hs, he⟩ := h (x - prefSum l n) ⟨sub_nonneg.mpr hx.1, by linarith [hx.2]⟩
    exact ⟨_, sum_of_endpoints hs A (fun i hi ↦ (hA i hi).1), by
      rwa [show x - (prefSum l n + ∑ i ∈ s, w i) = (x - prefSum l n) - ∑ i ∈ s, w i by ring]⟩

private abbrev copies (A : Set ℝ) (n : ℕ) := ∑ _i ∈ Finset.range n, A

private lemma near_end {a b t : ℝ} (ht : t ∈ Set.Icc a b) :
    |t - a| ≤ (b - a) / 2 ∨ |t - b| ≤ (b - a) / 2 := by
  rw [abs_of_nonneg (sub_nonneg.mpr ht.1), abs_of_nonpos (sub_nonpos.mpr ht.2)]
  by_cases h : t - a ≤ (b-a)/2
  · exact Or.inl h
  · exact Or.inr (by linarith)

private lemma repeat_upper {A : Set ℝ} {d r : ℝ} (h₀ : 0 ∈ A) (h₁ : d ∈ A)
    (hA : A ⊆ Set.Icc 0 d) (hr : 0 ≤ r)
    (hcover : ∀ x ∈ Set.Icc 0 d, ∃ y ∈ A, |x - y| ≤ r) (n : ℕ) :
    hausdorffDist (Set.Icc 0 (((n : ℝ) + 1) * d)) (copies A (n+1)) ≤ r := by
  have hd : 0 ≤ d := (hA h₀).2
  have cov (k : ℕ) : ∀ t ∈ Set.Icc 0 (((k : ℝ)+1)*d), ∃ z ∈ copies A (k+1), |t-z| ≤ r := by
    induction k with
    | zero => simpa [copies] using hcover
    | succ k ih =>
      intro t ht
      rw [copies, sum_range_succ]
      by_cases h : t ≤ ((k : ℝ)+1)*d
      · obtain ⟨z, hz, H⟩ := ih t ⟨ht.1,h⟩
        exact ⟨z+0, Set.add_mem_add hz h₀, by simpa only [add_zero] using H⟩
      · have hkd : d ≤ ((k : ℝ)+1)*d := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hd]
        have ht' := ht.2; push_cast at ht'
        obtain ⟨z, hz, H⟩ := ih (t-d) ⟨by linarith, by linarith⟩
        exact ⟨z+d, Set.add_mem_add hz h₁, by rwa [show t - (z+d) = t-d-z by ring]⟩
  apply hausdorffDist_le_of_mem_dist hr (fun t ht ↦ by simpa [Real.dist_eq] using cov n t ht)
  intro y hy
  obtain ⟨f, hf, hfy⟩ := (Set.mem_finsetSum ..).mp hy
  refine ⟨y, ⟨hfy ▸ sum_nonneg (fun i hi ↦ (hA (hf hi)).1), ?_⟩, by simpa using hr⟩
  have H := sum_le_sum (g := fun _ ↦ d) (fun i hi ↦ (hA (hf hi)).2)
  simpa only [hfy, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using H

/-- **Only the two endpoints maximize the Hausdorff error of a repeated real sumset.**
Suppose $d>0$ and $A\subseteq[0,d]$ contains $0$ and $d$. For every integer $m\ge1$ the
Hausdorff distance between the $m$-fold sum of $A$ and $[0,md]$ is at most $d/2$. It equals
$d/2$ if and only if $A=\{0,d\}$. No closedness assumption on $A$ is needed.

Source: proved here. -/
theorem hausdorffDist_repeated_sumset_extremizer {A : Set ℝ} {d : ℝ} (hd : 0 < d)
    (h₀ : 0 ∈ A) (h₁ : d ∈ A) (hA : A ⊆ Set.Icc 0 d) (n : ℕ) :
    let D := hausdorffDist (Set.Icc 0 (((n : ℝ)+1)*d)) (∑ _i ∈ Finset.range (n+1), A)
    D ≤ d / 2 ∧ (D = d / 2 ↔ A = {0, d}) := by
  let I := Set.Icc 0 (((n : ℝ)+1)*d)
  let D := hausdorffDist I (copies A (n+1))
  change D ≤ d / 2 ∧ (D = d / 2 ↔ A = {0, d})
  have upper : D ≤ d / 2 := repeat_upper h₀ h₁ hA (half_pos hd).le (fun x hx ↦ by
    rcases near_end hx with h | h
    · exact ⟨0,h₀,by simpa using h⟩
    · exact ⟨d,h₁,by simpa using h⟩) n
  refine ⟨upper, ⟨fun he ↦ ?_, fun he ↦ ?_⟩⟩
  · apply Set.Subset.antisymm _ (fun x hx ↦ (mem_insert_iff.mp hx).elim
      (fun h ↦ h ▸ h₀) (fun h ↦ mem_singleton_iff.mp h ▸ h₁))
    intro a ha; by_contra hn
    have hn' : a ≠ 0 ∧ a ≠ d := by simpa using hn
    have ha₀ := (hA ha).1.lt_of_ne hn'.1.symm
    have had := (hA ha).2.lt_of_ne hn'.2
    let r := max a (d-a) / 2
    have hsmall : r < d/2 := by dsimp [r]; apply div_lt_div_of_pos_right _ (by norm_num); grind
    have hR : D ≤ r := repeat_upper h₀ h₁ hA (by dsimp [r]; positivity) (fun x hx ↦ by
      by_cases h : x ≤ a
      · have hb : a/2 ≤ r := by dsimp [r]; linarith [le_max_left a (d-a)]
        rcases near_end (show x ∈ Set.Icc 0 a from ⟨hx.1,h⟩) with H | H
        · exact ⟨0,h₀,(by simpa using H : |x-0| ≤ a/2).trans hb⟩
        · exact ⟨a,ha,(by simpa using H : |x-a| ≤ a/2).trans hb⟩
      · have hb : (d-a)/2 ≤ r := by dsimp [r]; linarith [le_max_right a (d-a)]
        rcases near_end (show x ∈ Set.Icc a d from ⟨le_of_not_ge h,hx.2⟩) with H | H
        · exact ⟨a,ha,H.trans hb⟩
        · exact ⟨d,h₁,H.trans hb⟩) n
    linarith
  · subst A
    let B := copies ({0,d} : Set ℝ) (n+1)
    have hmem : d / 2 ∈ I := by
      refine ⟨(half_pos hd).le, ?_⟩
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hd.le]
    have finiteB (k : ℕ) : (copies ({0,d} : Set ℝ) k).Finite := by
      induction k with
      | zero => simp [copies]
      | succ k ih => rw [copies, sum_range_succ]; exact ih.add (by simp)
    have z : 0 ∈ B := (Set.mem_finsetSum ..).mpr ⟨fun _ ↦ 0, fun _ ↦ mem_insert .., by simp⟩
    have hl : d / 2 ≤ infDist (d/2) B := by
      apply (le_infDist (nonempty_of_mem z)).mpr
      intro y hy
      obtain ⟨s, hs, rfl⟩ := endpoint_subset (w := fun _ ↦ d) hy
      have hgap := split_subsum (fun _ ↦ d) (Nat.zero_lt_succ n) (fun _ _ ↦ hd.le)
        monotoneOn_const s hs
      rw [Real.dist_eq]; rcases hgap with H | H
      · simp only [prefSum, range_zero, sum_empty] at H
        exact le_trans (by linarith) (le_abs_self _)
      · exact le_trans (by linarith) (neg_le_abs _)
    apply upper.antisymm
    have hfin := hausdorffEDist_ne_top_of_nonempty_of_bounded (nonempty_of_mem hmem)
      (nonempty_of_mem z) (isBounded_Icc ..) (finiteB _).isBounded
    exact hl.trans (infDist_le_hausdorffDist_of_mem hmem hfin)

end Real
