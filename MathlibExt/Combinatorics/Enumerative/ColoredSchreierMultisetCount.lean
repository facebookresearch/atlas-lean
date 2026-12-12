/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.Combinatorics.Enumerative.SchreierParentBBinomial
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Colored Schreier multiset counts

For positive $s$ and $p$, counting by size after removing the required pair $(n,0)$
gives the binomial formula for $1 \le n \le sp+1$. For $n \ge sp+2$, Vandermonde's
identity separates the colors selected at $n-1$ from the remaining choices and gives
the recurrence directly, without the paper's parent sequence. For positive $s$, $p$ and $n$,
shifting the index in the binomial sum identifies the count with a term of that parent sequence.

## References

* Hùng Việt Chu, Yubo Geng, Julian King, Steven J. Miller, Garrett Tresch and Zachary Louis
  Vasseur, *Linear Recurrences from Counting Schreier-Type Multisets*, INTEGERS 26 (2026),
  [Article A53](https://math.colgate.edu/~integers/aa53/aa53.pdf), Theorem 2, Section 3,
  and Lemma 1 (p. 11).
-/

namespace MetaMathlibExt

open Finset

@[expose] public section

/-- **Counting colored Schreier-type multisets.** For natural numbers $s$, $p$ and $n$, give each
of $1, \dots, n - 1$ the $s$ colors $0, \dots, s - 1$, writing $k_c$ for $k$ with color $c$, and
let $n$ appear once, uncolored. Then $|B^{(s)}_{p,n}|$ is the number of sets $F$ of colored
integers drawn from $\{1_0, \dots, 1_{s-1}, \dots, (n-1)_0, \dots, (n-1)_{s-1}, n\}$ that
contain $n$ and satisfy $\min F \ge p|F|$, where the minimum is taken over the underlying
integers.

Source: Hùng Việt Chu, Yubo Geng, Julian King, Steven J. Miller, Garrett Tresch and Zachary Louis
Vasseur, *Linear Recurrences from Counting Schreier-Type Multisets*, INTEGERS 26 (2026),
Article A53, Section 1 (definition of `B^{(s)}_{p,n}`). -/
def coloredSchreierMultisetCount (s p n : ℕ) : ℕ :=
  ((Finset.Icc 1 (n - 1) ×ˢ Finset.range s ∪ {(n, 0)}).powerset.filter fun F =>
    (n, 0) ∈ F ∧ ∀ x ∈ F, p * F.card ≤ x.1).card

end

/-- **Counting colored Schreier-type multisets by size.** For positive $p$, the number
$|B^{(s)}_{p,n}|$ of colored Schreier-type multisets equals the sum, over
$1 \le k \le \lfloor n/p \rfloor$, of the number of $(k-1)$-element subsets of
$[kp,n) \times \{0, \dots, s-1\}$. -/
public theorem coloredSchreierMultisetCount_eq_sum_powersetCard (s n : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    coloredSchreierMultisetCount s p n =
      ∑ k ∈ Icc 1 (n / p), ((Ico (k * p) n ×ˢ range s).powersetCard (k - 1)).card := by
  unfold coloredSchreierMultisetCount
  rw [card_eq_sum_card_fiberwise (f := Finset.card) (t := Icc 1 (n / p))]
  · refine sum_congr rfl fun k hk => ?_
    obtain ⟨hk₁, hk₂⟩ := mem_Icc.mp hk
    have hkp : k * p ≤ n := (Nat.le_div_iff_mul_le hp).mp hk₂
    have hk₀ : 1 ≤ k * p := Nat.mul_pos hk₁ hp
    have hnot (G : Finset (ℕ × ℕ)) (hG : G ∈ (Ico (k * p) n ×ˢ range s).powersetCard (k - 1)) :
        (n, 0) ∉ G := fun h =>
      (Nat.lt_irrefl n) (mem_Ico.mp (mem_product.mp ((mem_powersetCard.mp hG).1 h)).1).2
    refine card_nbij' (fun F => F.erase (n, 0)) (insert (n, 0)) ?_ ?_ ?_ ?_
    · intro F hF
      simp only [mem_coe, mem_filter, mem_powerset] at hF
      obtain ⟨⟨hsub, htop, hmin⟩, hcard⟩ := hF
      apply mem_powersetCard.mpr
      have herase : (F.erase (n, 0)).card = k - 1 := by
        have := card_erase_add_one htop
        omega
      refine ⟨?_, herase⟩
      intro x hx
      obtain ⟨hne, hxF⟩ := mem_erase.mp hx
      rcases mem_union.mp (hsub hxF) with hxP | hxN
      · obtain ⟨hb, hc⟩ := mem_product.mp hxP
        refine mem_product.mpr ⟨mem_Ico.mpr ⟨?_, by have := (mem_Icc.mp hb).2; omega⟩, hc⟩
        simpa only [hcard, Nat.mul_comm p k] using hmin x hxF
      · exact (hne (mem_singleton.mp hxN)).elim
    · intro G hG
      obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hG
      have hsize : (insert (n, 0) G).card = k := by
        rw [card_insert_of_notMem (hnot G hG), hcard]
        omega
      simp only [mem_coe, mem_filter, mem_powerset]
      refine ⟨⟨?_, mem_insert_self _ _, ?_⟩, hsize⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl | hxG
        · exact mem_union_right _ (mem_singleton_self _)
        · obtain ⟨hb, hc⟩ := mem_product.mp (hsub hxG)
          obtain ⟨hl, hu⟩ := mem_Ico.mp hb
          exact mem_union_left _ (mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hc⟩)
      · intro x hx
        rw [hsize, Nat.mul_comm p k]
        rcases mem_insert.mp hx with rfl | hxG
        · exact hkp
        · exact (mem_Ico.mp (mem_product.mp (hsub hxG)).1).1
    · intro F hF
      exact insert_erase (mem_filter.mp (mem_filter.mp hF).1).2.1
    · intro G hG
      exact erase_insert (hnot G hG)
  · intro F hF
    obtain ⟨_, htop, hmin⟩ := (mem_filter.mp hF)
    exact mem_Icc.mpr ⟨card_pos.mpr ⟨_, htop⟩,
      (Nat.le_div_iff_mul_le hp).mpr (by simpa only [Nat.mul_comm] using hmin (n, 0) htop)⟩

-- This formula also holds beyond the initial window of the published theorem.
private theorem coloredCount_eq_sum_choose (s n : ℕ) {p : ℕ} (hs : 1 ≤ s) (hp : 1 ≤ p) :
    coloredSchreierMultisetCount s p n =
      ∑ k ∈ Icc 1 ((n * s + 1) / (p * s + 1)), ((n - k * p) * s).choose (k - 1) := by
  rw [coloredSchreierMultisetCount_eq_sum_powersetCard s n hp]
  simp only [card_powersetCard, card_product, Nat.card_Ico, card_range]
  have hcut (k : ℕ) : k ≤ (n * s + 1) / (p * s + 1) ↔ k * p * s + k ≤ n * s + 1 := by
    rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_add, ← Nat.mul_assoc, Nat.mul_one]
  symm
  refine sum_subset ?_ ?_
  · intro k hk
    obtain ⟨hk₁, hk₂⟩ := mem_Icc.mp hk
    refine mem_Icc.mpr ⟨hk₁, (Nat.le_div_iff_mul_le hp).mpr ?_⟩
    by_contra! h
    have hgap := Nat.mul_le_mul_right s (show n + 1 ≤ k * p by omega)
    rw [Nat.add_mul, Nat.one_mul] at hgap
    have := (hcut k).mp hk₂
    omega
  · intro k hk hnot
    obtain ⟨hk₁, hk₂⟩ := mem_Icc.mp hk
    have hbig : ¬ k ≤ (n * s + 1) / (p * s + 1) := fun h => hnot (mem_Icc.mpr ⟨hk₁, h⟩)
    rw [hcut] at hbig
    have hsum : (n - k * p) * s + k * p * s = n * s := by
      rw [← Nat.add_mul, Nat.sub_add_cancel ((Nat.le_div_iff_mul_le hp).mp hk₂)]
    exact Nat.choose_eq_zero_of_lt (by omega)

-- The coefficient for j optional elements, with out-of-range thresholds contributing zero.
private def coloredTerm (s p n j : ℕ) : ℕ :=
  if (j + 1) * p ≤ n then ((n - (j + 1) * p) * s).choose j else 0

private theorem coloredCount_eq_sum_range (s n b : ℕ) {p : ℕ} (hp : 1 ≤ p) (hb : n ≤ b) :
    coloredSchreierMultisetCount s p n = ∑ j ∈ range b, coloredTerm s p n j := by
  rw [coloredSchreierMultisetCount_eq_sum_powersetCard s n hp]
  simp only [card_powersetCard, card_product, Nat.card_Ico, card_range]
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, Nat.add_comm 1]
  refine (sum_congr rfl (fun j hj => ?_)).trans (sum_subset ?_ ?_)
  · have hj' : j + 1 ≤ n / p := by simpa only [mem_range, Nat.lt_iff_add_one_le] using hj
    rw [coloredTerm, ite_eq_left ((Nat.le_div_iff_mul_le hp).mp hj')]
  · exact range_mono ((Nat.div_le_self _ _).trans hb)
  · intro j _ hj
    rw [coloredTerm, ite_eq_right]
    exact fun h => hj (mem_range.mpr (by have := (Nat.le_div_iff_mul_le hp).mpr h; omega))

-- Vandermonde partitions the optional elements by how many come from the top color block.
private theorem coloredTerm_split {s p n : ℕ} (hp : 1 ≤ p) (hn : p + 1 ≤ n) (k : ℕ) :
    coloredTerm s p n k =
      ∑ i ∈ range (k + 1), s.choose i * coloredTerm s p (n - 1 - i * p) (k - i) := by
  have hshift (i : ℕ) (hi : i ≤ k) : (k - i + 1) * p + i * p = (k + 1) * p := by
    rw [← Nat.add_mul, show k - i + 1 + i = k + 1 by omega]
  have hpos (i : ℕ) : 0 < (k - i + 1) * p := Nat.mul_pos (by omega) hp
  have hguard (i : ℕ) (hi : i ≤ k) :
      (k - i + 1) * p ≤ n - 1 - i * p ↔ (k + 1) * p ≤ n - 1 := by
    have := hshift i hi
    have := hpos i
    omega
  by_cases h : (k + 1) * p ≤ n - 1
  · have htop : (n - (k + 1) * p) * s = s + (n - 1 - (k + 1) * p) * s := by
      rw [show n - (k + 1) * p = 1 + (n - 1 - (k + 1) * p) by omega, Nat.add_mul, Nat.one_mul]
    rw [coloredTerm, ite_eq_left (h.trans (Nat.sub_le _ _)), htop, Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
        (fun ij => s.choose ij.1 * ((n - 1 - (k + 1) * p) * s).choose ij.2) k]
    refine sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := by have := mem_range.mp hi; omega
    have := hshift i hik
    rw [coloredTerm, ite_eq_left ((hguard i hik).mpr h),
      show n - 1 - i * p - (k - i + 1) * p = n - 1 - (k + 1) * p by omega]
  · have hzero : coloredTerm s p n k = 0 := by
      rw [coloredTerm]
      split_ifs with hk <;> try rfl
      rw [show n - (k + 1) * p = 0 by omega, Nat.zero_mul]
      apply Nat.choose_eq_zero_of_lt
      by_contra! hk₀
      have heq : k = 0 := by omega
      simp [heq, show p ≤ n - 1 by omega] at h
    rw [hzero, sum_eq_zero]
    intro i hi
    have hi' := hguard i (Nat.le_of_lt_succ (mem_range.mp hi))
    rw [coloredTerm, ite_eq_right (fun hle => h (hi'.mp hle)), mul_zero]

private theorem coloredCount_recurrence {s p n : ℕ} (hs : 1 ≤ s) (hp : 1 ≤ p)
    (hn : s * p + 2 ≤ n) :
    coloredSchreierMultisetCount s p n =
      ∑ i ∈ range (s + 1), s.choose i * coloredSchreierMultisetCount s p (n - 1 - i * p) := by
  have hpn : p + 1 ≤ n := by have := Nat.le_mul_of_pos_left p hs; omega
  have hsn : s + 1 ≤ n := by have := Nat.le_mul_of_pos_right s hp; omega
  calc
    coloredSchreierMultisetCount s p n = ∑ k ∈ range n, coloredTerm s p n k :=
      coloredCount_eq_sum_range s n n hp le_rfl
    _ = ∑ k ∈ range n, ∑ i ∈ range (k + 1),
        s.choose i * coloredTerm s p (n - 1 - i * p) (k - i) :=
      sum_congr rfl fun k _ => coloredTerm_split hp hpn k
    _ = ∑ i ∈ range n, ∑ k ∈ Ico i n,
        s.choose i * coloredTerm s p (n - 1 - i * p) (k - i) := by
      simpa only [Nat.Ico_zero_eq_range] using
        (sum_Ico_Ico_comm 0 n
          (fun i k => s.choose i * coloredTerm s p (n - 1 - i * p) (k - i))).symm
    _ = ∑ i ∈ range n, s.choose i * coloredSchreierMultisetCount s p (n - 1 - i * p) := by
      refine sum_congr rfl fun i _ => ?_
      rw [sum_Ico_eq_sum_range, ← mul_sum]
      simp only [Nat.add_sub_cancel_left]
      rw [coloredCount_eq_sum_range s (n - 1 - i * p) (n - i) hp]
      have := Nat.le_mul_of_pos_right i hp
      omega
    _ = ∑ i ∈ range (s + 1), s.choose i * coloredSchreierMultisetCount s p (n - 1 - i * p) := by
      symm
      refine sum_subset (range_mono hsn) fun i _ hi => ?_
      rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le (Nat.le_of_not_gt (hi ∘ mem_range.mpr))),
        zero_mul]

/-- **Closed form and recurrence for colored Schreier multiset counts.** Let $s \ge 1$ and
$p \ge 1$, and write $|B^{(s)}_{p,n}|$ for the number of colored Schreier-type multisets. For
$1 \le n \le sp + 1$,
$$|B^{(s)}_{p,n}| = \sum_{k=1}^{\lfloor (ns+1)/(ps+1) \rfloor} \binom{(n - kp)s}{k - 1},$$
and for $n \ge sp + 2$,
$$|B^{(s)}_{p,n}| = \sum_{i=0}^{s} \binom{s}{i} \, |B^{(s)}_{p,n-1-ip}|.$$

Source: Hùng Việt Chu, Yubo Geng, Julian King, Steven J. Miller, Garrett Tresch and Zachary Louis
Vasseur, *Linear Recurrences from Counting Schreier-Type Multisets*, INTEGERS 26 (2026),
Article A53, Theorem 2 (`integers-2026-A53-thm-2`). -/
public theorem coloredSchreierMultisetCount_formula_and_recurrence {s p : ℕ} (hs : 1 ≤ s)
    (hp : 1 ≤ p) :
    (∀ n, 1 ≤ n → n ≤ s * p + 1 →
      coloredSchreierMultisetCount s p n =
        ∑ k ∈ Finset.Icc 1 ((n * s + 1) / (p * s + 1)), ((n - k * p) * s).choose (k - 1)) ∧
    ∀ n, s * p + 2 ≤ n →
      coloredSchreierMultisetCount s p n =
        ∑ i ∈ Finset.range (s + 1), s.choose i * coloredSchreierMultisetCount s p (n - 1 - i * p) :=
  ⟨fun n _ _ => coloredCount_eq_sum_choose s n hs hp, fun _ => coloredCount_recurrence hs hp⟩

/-- **Colored Schreier multiset counts are a subsequence of the parent sequence.** For all
positive integers $s$, $p$ and $n$, the number $|B^{(s)}_{p,n}|$ of colored Schreier-type
multisets equals the term $b^{(s)}_{p,ns-s+1}$ of the parent sequence $b^{(s)}_{p,m}$.

Source: Hùng Việt Chu, Yubo Geng, Julian King, Steven J. Miller, Garrett Tresch and Zachary Louis
Vasseur, *Linear Recurrences from Counting Schreier-Type Multisets*, INTEGERS 26 (2026),
Article A53, Lemma 1 (`integers-2026-A53-lem-1`). -/
public theorem coloredSchreierMultisetCount_eq_schreierParentB {s p n : ℕ} (hs : 1 ≤ s)
    (hp : 1 ≤ p) (hn : 1 ≤ n) :
    coloredSchreierMultisetCount s p n = schreierParentB s p (n * s - s + 1) := by
  let m := n * s - s + 1
  change coloredSchreierMultisetCount s p n = schreierParentB s p m
  have hm : 1 ≤ m := Nat.succ_pos _
  rw [coloredCount_eq_sum_choose s n hs hp, schreierParentB_eq_sum_choose hs hp hm]
  have hns : s ≤ n * s := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right s hn
  have hps : s * (p - 1) + s = s * p := by
    simpa only [Nat.mul_add, Nat.mul_one] using congrArg (s * ·) (Nat.sub_add_cancel hp)
  -- The cutoff becomes the same after shifting the index by one, even when n < p.
  have hcut (i : ℕ) : (s * p + 1) * i + s * (p - 1) + 1 ≤ m ↔
      i + 1 ≤ (n * s + 1) / (p * s + 1) := by
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos _), Nat.mul_comm p s, Nat.mul_comm (i + 1),
      Nat.mul_succ]
    simp only [m, Nat.succ_eq_add_one]
    omega
  symm
  refine sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
  · intro i hi
    exact mem_Icc.mpr ⟨Nat.succ_pos _, (hcut i).mp (mem_filter.mp hi).2⟩
  · intro i _ j _ hij
    exact Nat.succ.inj hij
  · intro k hk
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (mem_Icc.mp hk).1)
    have hi := (hcut i).mpr (mem_Icc.mp hk).2
    have hle : i ≤ (s * p + 1) * i := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    exact ⟨i, mem_filter.mpr ⟨mem_range.mpr (by omega), hi⟩, rfl⟩
  · intro i _
    have hmul : (i + 1) * p * s = s * p * i + s * p := by
      simp only [Nat.add_mul, Nat.one_mul]
      ac_rfl
    rw [Nat.add_sub_cancel, Nat.mul_sub_right_distrib, hmul]
    congr 1
    dsimp only [m]
    omega

end MetaMathlibExt
