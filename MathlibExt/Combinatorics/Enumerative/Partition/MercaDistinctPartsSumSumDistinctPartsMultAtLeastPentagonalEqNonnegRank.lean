/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.MercaDistinctPartsSum

/-!
# Pentagonal sums and nonnegative rank

For positive `m`, the pentagonal sum of `sumDistinctPartsMultAtLeast m` counts partitions
of nonnegative Dyson rank with multiplicity shifts and weights. The proof specializes the
residue-class identity to obtain the partition-count recurrence, then interchanges finite sums.

## References

- Cristina Ballantine, *Combinatorial Proofs of Merca's Identities Involving the Sum of Different
  Parts Congruent to r Modulo m in All Partitions of n*, INTEGERS 24 (2024), Article A15,
  Theorem 9 (i) (`integers-2024-A15-thm-9`).
-/

namespace MetaMathlibExt

@[expose] public section

private lemma pentagonal_ge_index (j : ℕ) : j ≤ j * (3 * j + 1) / 2 := by
  obtain rfl | hj := Nat.eq_zero_or_pos j
  · simp
  · exact (Nat.le_div_iff_mul_le (by decide)).mpr
      (Nat.mul_le_mul_left j (by omega))

private lemma residue_filter (n t : ℕ) (ht : t ≤ n + 1) :
    (Finset.range (t + 1)).filter (fun i => (n + 2) * i + 1 ≤ t) =
      if 1 ≤ t then {0} else ∅ := by
  ext i
  by_cases h : 1 ≤ t
  · simp only [h, ite_true, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hi⟩
      by_contra hn
      have hmul := Nat.le_mul_of_pos_right (n + 2) (Nat.pos_of_ne_zero hn)
      omega
    · rintro rfl
      simp [h]
  · have ht0 : t = 0 := by omega
    simp [ht0]

private lemma small_residue (n t : ℕ) (ht : t ≤ n + 1) :
    sumDistinctPartsModEq (n + 2) 1 t =
      if 1 ≤ t then Fintype.card (Nat.Partition (t - 1)) else 0 := by
  rw [sumDistinctPartsModEq_eq_sum_partition (n + 2) 1 t (by omega), residue_filter n t ht]
  split <;> simp

private lemma nonneg_rank_recurrence (n : ℕ) :
    ∑ j ∈ (Finset.range (n + 1)).filter (fun j => j * (3 * j + 1) / 2 ≤ n),
        (-1 : ℤ) ^ j * (Fintype.card (Nat.Partition (n - j * (3 * j + 1) / 2)) : ℤ) =
      ((Finset.univ.filter fun μ : Nat.Partition n => 0 ≤ dysonRank μ).card : ℤ) := by
  let S (k : ℕ) := (Finset.range (k + 1)).filter (fun j => j * (3 * j + 1) / 2 ≤ k)
  have h := sumDistinctPartsModEq_pentagonal_eq_nonnegRank (n + 2) 1 (n + 1) (by omega)
  rw [residue_filter n (n + 1) (by omega)] at h
  simp only [Nat.le_add_left 1 n, ite_true, Finset.sum_singleton, mul_zero, zero_add,
    Nat.cast_one, one_mul] at h
  have hs : S n ⊆ S (n + 1) := by
    intro j hj
    simp only [S, Finset.mem_filter, Finset.mem_range] at hj ⊢
    omega
  calc
    _ = ∑ j ∈ S n, (-1 : ℤ) ^ j * (sumDistinctPartsModEq (n + 2) 1
          (n + 1 - j * (3 * j + 1) / 2) : ℤ) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjn := (Finset.mem_filter.mp hj).2
      rw [small_residue n _ (Nat.sub_le ..), ite_eq_left (by omega)]
      have hsub : n + 1 - j * (3 * j + 1) / 2 - 1 = n - j * (3 * j + 1) / 2 := by omega
      rw [hsub]
    _ = ∑ j ∈ S (n + 1), (-1 : ℤ) ^ j * (sumDistinctPartsModEq (n + 2) 1
          (n + 1 - j * (3 * j + 1) / 2) : ℤ) := by
      apply Finset.sum_subset hs
      intro j hj hnot
      have hle := pentagonal_ge_index j
      have hoff : ¬ j * (3 * j + 1) / 2 ≤ n := by
        intro hn
        apply hnot
        simp only [S, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hn⟩
      rw [small_residue n _ (Nat.sub_le ..), ite_eq_right (by omega), Nat.cast_zero, mul_zero]
    _ = _ := h

/-- **Pentagonal sum of $s_m$ and nonnegative rank.** Let $m \ge 1$ and $n$ be natural numbers.
Write $s_m(k)$ for the sum of the different parts that appear at least $m$ times in partitions
of $k$, and $N(k)$ for the number of partitions of $k$ with nonnegative Dyson rank. Then
$$
\sum_{j \ge 0,\ j(3j+1)/2 \le n} (-1)^j s_m\bigl(n - j(3j+1)/2\bigr)
= \sum_{j \ge 0,\ mj \le n} j\, N(n - mj).
$$

The paper says $m \ge 0$; the theorem assumes $m \ge 1$, since for $m = 0$ the condition
$mj \le n$ no longer bounds $j$ in the paper's sum.

Source: Cristina Ballantine, *Combinatorial Proofs of Merca's Identities Involving the Sum of
Different Parts Congruent to r Modulo m in All Partitions of n*, INTEGERS 24 (2024),
Article A15, Theorem 9 (i) (`integers-2024-A15-thm-9`). -/
public theorem sumDistinctPartsMultAtLeast_pentagonal_eq_nonnegRank (m n : ℕ)
    (hm : 0 < m) :
    ∑ j ∈ (Finset.range (n + 1)).filter (fun j => j * (3 * j + 1) / 2 ≤ n),
        (-1 : ℤ) ^ j * (sumDistinctPartsMultAtLeast m (n - j * (3 * j + 1) / 2) : ℤ)
      = ∑ j ∈ (Finset.range (n + 1)).filter (fun j => m * j ≤ n),
          (j : ℤ) *
            ((Finset.univ.filter fun μ : Nat.Partition (n - m * j) => 0 ≤ dysonRank μ).card : ℤ)
    := by
  let S (k : ℕ) := (Finset.range (k + 1)).filter (fun i => i * (3 * i + 1) / 2 ≤ k)
  let T (k : ℕ) := (Finset.range (k + 1)).filter (fun j => m * j ≤ k)
  let P (k : ℕ) : ℤ := Fintype.card (Nat.Partition k)
  let F (i j : ℕ) : ℤ := (-1) ^ i * ((j : ℤ) * P (n - i * (3 * i + 1) / 2 - m * j))
  calc
    _ = ∑ i ∈ S n, ∑ j ∈ T (n - i * (3 * i + 1) / 2), F i j := by
      simp only [sumDistinctPartsMultAtLeast_eq_sum_partition m _ hm, Nat.cast_sum,
        Nat.cast_mul, Finset.mul_sum, S, T, P, F]
    _ = ∑ j ∈ T n, ∑ i ∈ S (n - m * j), F i j := by
      apply Finset.sum_comm'
      intro i j
      have hi := pentagonal_ge_index i
      have hj : j ≤ m * j := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right j (by omega : 1 ≤ m)
      simp only [S, T, Finset.mem_filter, Finset.mem_range_succ_iff]
      omega
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← nonneg_rank_recurrence (n - m * j), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [F, P]
      rw [Nat.sub_sub, Nat.sub_sub, Nat.add_comm (i * (3 * i + 1) / 2)]
      exact mul_left_comm _ _ _

end

end MetaMathlibExt
