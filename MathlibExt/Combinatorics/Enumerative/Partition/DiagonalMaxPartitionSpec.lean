/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.ExtremalDiagonalSequences
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD

/-!
# The maximal partition of a diagonal normal form

For `q > 0` and natural multiplicities `s`, the prescribed rows are positive and strictly
ordered. Their total is the staircase size plus `∑ k ∈ Finset.Icc 1 q, k * s k`; they have the
prescribed diagonals, and the gaps between the rows recover the multiplicities.

## References

* Michael Neubauer and Harmony Vargas, *Diagonal Sequences of Integer Partitions*,
  INTEGERS 25 (2025), Article A60, pp. 1–17, Proposition 1 (pp. 4–5).
* The diagonal calculation uses `diagonalSequence_max_eq_min_and_multiset` in
  `MathlibExt.Combinatorics.Enumerative.Partition.ExtremalDiagonalSequences`.
-/

namespace MetaMathlibExt

open Finset

-- Each s k contributes once in each of the first k rows.
private theorem sum_diagonalMaxPartition (q : ℕ) (s : ℕ → ℕ) :
    (diagonalMaxPartition q s).sum = q * (q + 1) / 2 + ∑ k ∈ Icc 1 q, k * s k := by
  have hstairs : (∑ j ∈ range q, (q - j)) = q * (q + 1) / 2 := by
    calc
      _ = ∑ j ∈ range q, (j + 1) := by
        rw [← sum_range_reflect (fun j => q - j) q]
        apply sum_congr rfl
        intro j hj
        have := mem_range.mp hj
        omega
      _ = ∑ j ∈ range (q + 1), j := by rw [sum_range_succ']; simp
      _ = _ := by rw [sum_range_id]; simp [Nat.mul_comm]
  have htail : (∑ j ∈ range q, ∑ k ∈ Icc (j + 1) q, s k) =
      ∑ k ∈ Icc 1 q, k * s k := by
    calc
      _ = ∑ j ∈ range q, ∑ k ∈ Icc 1 q, if j < k then s k else 0 := by
        refine sum_congr rfl fun j _ => ?_
        rw [← sum_filter]
        congr 1
        ext k
        simp only [mem_filter, mem_Icc]
        omega
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun k hk => ?_
        rw [← sum_filter]
        have hkq := (mem_Icc.mp hk).2
        have hf : ((range q).filter (· < k)) = range k := by
          ext j
          simp only [mem_filter, mem_range]
          omega
        rw [hf, sum_const, card_range, nsmul_eq_mul]
        rfl
  rw [diagonalMaxPartition, ← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_range]
  change (∑ j ∈ range q, (q - j + ∑ k ∈ Icc (j + 1) q, s k)) = _
  rw [sum_add_distrib, hstairs, htail]

/-- **The maximal partition has the prescribed diagonal normal form.** Let $q > 0$ and let
$s_1, \dots, s_q$ be natural numbers with $q(q+1)/2 + \sum_{k=1}^{q} k s_k = n$, and let
$\bar\alpha = (\bar\alpha_1, \dots, \bar\alpha_q)$ with
$\bar\alpha_i = q - i + 1 + \sum_{k=i}^{q} s_k$. Then the entries of $\bar\alpha$ are positive,
sum to $n$ and are strictly decreasing; the diagonal sequence of $\bar\alpha$ is
$(1, 2, \dots, q, q^{(s_q)}, (q-1)^{(s_{q-1})}, \dots, 1^{(s_1)})$ followed by zeros, where
$v^{(m)}$ denotes $m$ copies of $v$; $s_i = \bar\alpha_i - \bar\alpha_{i+1} - 1$ for
$1 \le i < q$; and $s_q = \bar\alpha_q - 1$.

Source: Michael Neubauer and Harmony Vargas, *Diagonal Sequences of Integer Partitions*,
INTEGERS 25 (2025), Article A60, Proposition 1. -/
public theorem diagonalMaxPartition_spec (n q : ℕ) (hq : 0 < q) (s : ℕ → ℕ)
    (hn : q * (q + 1) / 2 + ∑ k ∈ Finset.Icc 1 q, k * s k = n) :
    ((diagonalMaxPartition q s).sum = n ∧ ∀ x ∈ diagonalMaxPartition q s, 0 < x) ∧
    (diagonalMaxPartition q s).SortedGT ∧
    diagonalSequence ↑(diagonalMaxPartition q s) = diagonalOfList (diagonalNormalForm q s) ∧
    (∀ i ∈ Finset.Ico 1 q, s i =
      (diagonalMaxPartition q s).getD (i - 1) 0 - (diagonalMaxPartition q s).getD i 0 - 1) ∧
    s q = (diagonalMaxPartition q s).getD (q - 1) 0 - 1 := by
  have hlen : (diagonalMaxPartition q s).length = q := by simp [diagonalMaxPartition]
  have hrow (j : ℕ) (hj : j < q) : (diagonalMaxPartition q s).getD j 0 =
      q - j + ∑ k ∈ Icc (j + 1) q, s k := by
    have hj' : j < (diagonalMaxPartition q s).length := by rwa [hlen]
    rw [List.getD_eq_getElem _ _ hj']
    simp [diagonalMaxPartition, List.getElem_range]
  obtain ⟨hmax, hmin, _⟩ := diagonalSequence_max_eq_min_and_multiset q s
  refine ⟨⟨(sum_diagonalMaxPartition q s).trans hn, ?_⟩, ?_, hmax.trans hmin, ?_, ?_⟩
  · intro x hx
    rw [diagonalMaxPartition, List.mem_map] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    have := List.mem_range.mp hj
    omega
  · apply List.sortedGT_of_getElem_gt_getElem_of_lt
    intro i j hi hj hji
    have hiq : i < q := hlen ▸ hi
    have hjq : j < q := hlen ▸ hj
    rw [← List.getD_eq_getElem _ 0 hi, ← List.getD_eq_getElem _ 0 hj, hrow i hiq, hrow j hjq]
    have hsum : (∑ k ∈ Icc (i + 1) q, s k) ≤ ∑ k ∈ Icc (j + 1) q, s k :=
      sum_le_sum_of_subset (Icc_subset_Icc (by omega) le_rfl)
    omega
  · intro i hi
    obtain ⟨hi, hiq⟩ := mem_Ico.mp hi
    rw [hrow _ (by omega), hrow _ hiq, show i - 1 + 1 = i by omega]
    have hinter : Icc i q = (Icc (i + 1) q).cons i (by simp) := by
      ext k
      simp only [mem_Icc, mem_cons]
      omega
    rw [hinter, sum_cons]
    omega
  · rw [hrow _ (by omega), show q - 1 + 1 = q by omega, Icc_self, sum_singleton]
    omega

end MetaMathlibExt
