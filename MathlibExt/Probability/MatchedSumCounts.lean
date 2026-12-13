/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Measurement.Scales
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Finset.Lattice.Union

/-!
# Counts below a threshold for matched sums

Sort two samples, split both after the first $k$ entries, and reverse each block separately
in the matching. This one permutation gives exactly $k$ sums at or below a threshold whenever
any permutation does. The two tests for the blocks amount to checking two antidiagonals of
the sorted addition table.
-/

public section

open Finset MathlibExt.Probability.Statistics.Measurement

namespace Real

variable {n : ℕ}

/-- **Number of matched sums at or below a threshold.**
Given two real samples of size $n$ and a permutation $e$ of their indices, count the
indices $i$ with $x_i+y_{e(i)}\le t$. Equal values count at each occurrence.

Source: defined here. -/
@[expose] noncomputable def matchedSumCount (x y : Fin n → ℝ) (t : ℝ)
    (e : Equiv.Perm (Fin n)) : ℕ :=
  (univ.filter fun i ↦ x i + y (e i) ≤ t).card

private abbrev low (x y : Fin n → ℝ) (t : ℝ) (k : ℕ) :=
  ∀ i j : Fin n, i.val + j.val + 1 = k → x i + y j ≤ t
private abbrev high (x y : Fin n → ℝ) (t : ℝ) (k : ℕ) :=
  ∀ i j : Fin n, i.val + j.val + 1 = n + k → t < x i + y j

private lemma low_of_count {x y : Fin n → ℝ} (hx : Monotone x) (hy : Monotone y) {t : ℝ}
    {k : ℕ} {e : Equiv.Perm (Fin n)} (hk : k ≤ matchedSumCount x y t e) : low x y t k := by
  intro i j hij; by_contra! h
  let S := univ.filter fun p ↦ x p + y (e p) ≤ t
  have hsub : S ⊆ Iio i ∪ (Iio j).map e.symm.toEmbedding := by
    intro p hp; by_cases H : p < i
    · exact mem_union_left _ (mem_Iio.mpr H)
    · have H' : e p < j := by
        by_contra! hj
        exact h.not_ge ((add_le_add (hx (le_of_not_gt H)) (hy hj)).trans (mem_filter.mp hp).2)
      exact mem_union_right _ (mem_map.mpr ⟨e p,mem_Iio.mpr H',e.symm_apply_apply _⟩)
  have H := (card_le_card hsub).trans (card_union_le ..)
  simp only [card_map, Fin.card_Iio] at H
  change k ≤ S.card at hk; omega

private lemma high_of_count {x y : Fin n → ℝ} (hx : Monotone x) (hy : Monotone y) {t : ℝ}
    {k : ℕ} {e : Equiv.Perm (Fin n)} (hk : matchedSumCount x y t e ≤ k) : high x y t k := by
  intro i j hij; by_contra! h
  let S := univ.filter fun p ↦ ¬ x p + y (e p) ≤ t
  have hsub : S ⊆ Ioi i ∪ (Ioi j).map e.symm.toEmbedding := by
    intro p hp; by_cases H : i < p
    · exact mem_union_left _ (mem_Ioi.mpr H)
    · have H' : j < e p := by
        by_contra! hj
        exact (mem_filter.mp hp).2 ((add_le_add (hx (le_of_not_gt H)) (hy hj)).trans h)
      exact mem_union_right _ (mem_map.mpr ⟨e p,mem_Ioi.mpr H',e.symm_apply_apply _⟩)
  have H := (card_le_card hsub).trans (card_union_le ..)
  simp only [card_map, Fin.card_Ioi] at H
  have hc := card_filter_add_card_filter_not (s := univ) (fun p ↦ x p + y (e p) ≤ t)
  change matchedSumCount x y t e + S.card = _ at hc; rw [card_univ, Fintype.card_fin] at hc
  have := i.isLt; have := j.isLt; omega

private def splitRev (k : ℕ) (hk : k ≤ n) (i : Fin n) : Fin n :=
  ⟨if i.val < k then k - 1 - i.val else n + k - 1 - i.val, by split_ifs <;> omega⟩

private def splitPerm (k : ℕ) (hk : k ≤ n) : Equiv.Perm (Fin n) :=
  let h : Function.Involutive (splitRev k hk) := by
    intro i; apply Fin.ext; simp only [splitRev]; split_ifs <;> omega
  ⟨_, _, h, h⟩

private lemma prefix_card {k : ℕ} (hk : k ≤ n) :
    (univ.filter (fun i : Fin n ↦ i.val < k)).card = k := by
  rcases lt_or_eq_of_le hk with h | rfl
  · let j : Fin n := ⟨k,h⟩
    have H : univ.filter (fun i : Fin n ↦ i.val < k) = Iio j := by ext i; simp [j, Fin.lt_def]
    rw [H, Fin.card_Iio]
  · simp

private lemma achieve_low {x y : Fin n → ℝ} {t : ℝ} {k : ℕ} (hk : k ≤ n) (h : low x y t k) :
    k ≤ matchedSumCount x y t (splitPerm k hk) := by
  apply (prefix_card hk).ge.trans
  apply card_le_card
  intro p hp; have hlt := (mem_filter.mp hp).2
  apply mem_filter.mpr; refine ⟨mem_univ _, h p _ ?_⟩
  change p.val + (if p.val < k then k-1-p.val else n+k-1-p.val) + 1 = k
  rw [ite_eq_left hlt]; omega

private lemma achieve_high {x y : Fin n → ℝ} {t : ℝ} {k : ℕ} (hk : k ≤ n) (h : high x y t k) :
    matchedSumCount x y t (splitPerm k hk) ≤ k := by
  calc (univ.filter (fun p ↦ x p + y (splitPerm k hk p) ≤ t)).card ≤
      (univ.filter (fun p : Fin n ↦ p.val < k)).card := by
        apply card_le_card; intro p hp; apply mem_filter.mpr; refine ⟨mem_univ _, ?_⟩
        by_contra! hge
        apply (h p (splitPerm k hk p) ?_).not_ge (mem_filter.mp hp).2
        change p.val + (if p.val < k then k-1-p.val else n+k-1-p.val) + 1 = n+k
        rw [ite_eq_right (not_lt.mpr hge)]; have := p.isLt; omega
    _ = k := prefix_card hk

private lemma conj_count (x y : Fin n → ℝ) (t : ℝ) (s r e : Equiv.Perm (Fin n)) :
    matchedSumCount (x ∘ s) (y ∘ r) t ((s.trans e).trans r.symm) = matchedSumCount x y t e := by
  unfold matchedSumCount
  simp only [Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  apply card_bij' (fun i _ ↦ s i) (fun j _ ↦ s.symm j)
  · intro i hi; simpa using hi
  · intro j hj; simpa using hj
  · exact fun _ _ ↦ s.symm_apply_apply _
  · exact fun _ _ ↦ s.apply_symm_apply _

private lemma from_sorted (x y : Fin n → ℝ) (t : ℝ) (e : Equiv.Perm (Fin n)) :
    ∃ s : Equiv.Perm (Fin n), matchedSumCount x y t s =
      matchedSumCount (orderStatistic x) (orderStatistic y) t e := by
  let a := Tuple.sort x
  let b := Tuple.sort y
  let s := (a.symm.trans e).trans b
  refine ⟨s, ?_⟩
  have he : (a.trans s).trans b.symm = e := by ext i; simp [s]
  exact (conj_count x y t a b s).symm.trans (congrArg (matchedSumCount (x ∘ a) (y ∘ b) t) he)

/-- **Exactly which numbers of matched sums lie at or below a threshold.**
Let $a_i,b_i$ be the increasing order statistics of two real samples of size $n$, with
indices starting at zero. A permutation gives exactly $k$ sums at most $t$, for $k\le n$,
if and only if $a_i+b_j\le t$ for every $i+j=k-1$ (no such pairs if $k=0$) and
$a_i+b_j>t$ for every $i+j=n+k-1$. Ties at $t$ belong to the first group.

Source: proved here. -/
theorem exists_matchedSumCount_eq_iff (x y : Fin n → ℝ) (t : ℝ) {k : ℕ} (hk : k ≤ n) :
    (∃ e, matchedSumCount x y t e = k) ↔
      (∀ i j : Fin n, i.val + j.val + 1 = k → orderStatistic x i + orderStatistic y j ≤ t) ∧
      (∀ i j : Fin n, i.val + j.val + 1 = n+k → t < orderStatistic x i + orderStatistic y j) := by
  constructor
  · rintro ⟨e, he⟩
    have H := (conj_count x y t (Tuple.sort x) (Tuple.sort y) e).trans he
    exact ⟨low_of_count (monotone_orderStatistic x) (monotone_orderStatistic y) H.ge,
      high_of_count (monotone_orderStatistic x) (monotone_orderStatistic y) H.le⟩
  · rintro ⟨hl,hu⟩
    obtain ⟨s,hs⟩ := from_sorted x y t (splitPerm k hk)
    exact ⟨s, hs.trans (le_antisymm (achieve_high hk hu) (achieve_low hk hl))⟩

/-- **There are no gaps among attainable threshold counts of matched sums.**
If one pairing of two real samples puts at most $k$ sums below or at $t$, and another
pairing puts at least $k$ there, some pairing realizes exactly $k$.

Source: proved here. -/
theorem exists_matchedSumCount_between (x y : Fin n → ℝ) (t : ℝ) {k : ℕ}
    (e f : Equiv.Perm (Fin n)) (he : matchedSumCount x y t e ≤ k)
    (hf : k ≤ matchedSumCount x y t f) :
    ∃ g, matchedSumCount x y t g = k := by
  have hk : k ≤ n := hf.trans (by
    unfold matchedSumCount; exact (card_le_univ _).trans_eq (Fintype.card_fin _))
  apply (exists_matchedSumCount_eq_iff x y t hk).mpr
  have H := conj_count x y t (Tuple.sort x) (Tuple.sort y)
  exact ⟨low_of_count (monotone_orderStatistic x) (monotone_orderStatistic y)
    (hf.trans_eq (H f).symm),
    high_of_count (monotone_orderStatistic x) (monotone_orderStatistic y) ((H e).trans_le he)⟩

private noncomputable abbrev qsum (x y : Fin n → ℝ) (e : Equiv.Perm (Fin n)) (r : Fin n) :=
  orderStatistic (fun i ↦ x i + y (e i)) r

private lemma quantile_le (x y : Fin n → ℝ) (e : Equiv.Perm (Fin n)) (r : Fin n) (t : ℝ) :
    qsum x y e r ≤ t ↔ r.val < matchedSumCount x y t e := by
  let z (i : Fin n) := x i + y (e i)
  let s := Tuple.sort z
  have H : (univ.filter (fun i ↦ z (s i) ≤ t)).card = matchedSumCount x y t e := by
    apply card_bij' (fun i _ ↦ s i) (fun j _ ↦ s.symm j)
    · intro i hi; simpa [z] using hi
    · intro j hj; simpa [z] using hj
    · exact fun _ _ ↦ s.symm_apply_apply _
    · exact fun _ _ ↦ s.apply_symm_apply _
  rw [← H]
  exact (Tuple.lt_card_le_iff_apply_le_of_monotone (f := orderStatistic z)
    (monotone_orderStatistic z)).symm

/-- **Two antidiagonals determine threshold bounds for a matched-sum order statistic.**
For two samples of size $n$, write $a_i,b_i$ for their sorted values. Fix rank $r$ counting
from zero. Some pairing has its rank-$r$ sum at most $t$ exactly when every $a_i+b_j$ with
$i+j=r$ is at most $t$. Some pairing has its rank-$r$ sum strictly above $t$ exactly when
every $a_i+b_j$ with $i+j=n+r-1$ is strictly above $t$. The pairings need not agree.

Source: proved here. -/
theorem matchedSum_orderStatistic_thresholds (x y : Fin n → ℝ) (r : Fin n) (t : ℝ) :
    ((∃ e : Equiv.Perm (Fin n), orderStatistic (fun i ↦ x i + y (e i)) r ≤ t) ↔
      ∀ i j : Fin n, i.val + j.val = r.val → orderStatistic x i + orderStatistic y j ≤ t) ∧
    ((∃ e : Equiv.Perm (Fin n), t < orderStatistic (fun i ↦ x i + y (e i)) r) ↔
      ∀ i j : Fin n, i.val + j.val + 1 = n + r.val →
        t < orderStatistic x i + orderStatistic y j) := by
  have hx := monotone_orderStatistic x
  have hy := monotone_orderStatistic y
  have H := conj_count x y t (Tuple.sort x) (Tuple.sort y)
  constructor
  · constructor
    · rintro ⟨e,he⟩ i j hij
      have hc := (quantile_le x y e r t).mp he
      exact low_of_count hx hy (k := r.val + 1) (hc.trans_eq (H e).symm) i j (by omega)
    · intro h
      obtain ⟨e,he⟩ := from_sorted x y t (splitPerm (r.val + 1) r.isLt)
      apply Exists.intro e; apply (quantile_le x y e r t).mpr
      exact he ▸ achieve_low r.isLt (fun i j H ↦ h i j (by omega))
  · constructor
    · rintro ⟨e,he⟩
      have hc := le_of_not_gt (fun h ↦ he.not_ge ((quantile_le x y e r t).mpr h))
      exact high_of_count hx hy ((H e).trans_le hc)
    · intro h
      obtain ⟨e,he⟩ := from_sorted x y t (splitPerm r.val r.isLt.le)
      refine ⟨e, lt_of_not_ge (fun hle ↦ ?_)⟩
      have hc := (quantile_le x y e r t).mp hle
      exact hc.not_ge (he.trans_le (achieve_high r.isLt.le h))

end Real
