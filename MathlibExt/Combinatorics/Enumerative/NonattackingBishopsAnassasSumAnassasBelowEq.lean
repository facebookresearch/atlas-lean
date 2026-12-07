/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.NonattackingBishopsAnassas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.AnassasBelowDiagonal

/-!
# Total number of nonattacking anassas

This module gives the total number of nonattacking anassas on a square board.

Source: Eder G. Santos, *Counting Nonattacking Chess Piece Placements: Bishops and Anassas*,
Journal of Integer Sequences 28 (2025), Article 25.8.6, Theorem 13.
-/

namespace MetaMathlibExt

open Finset

private theorem binomial_moment (n j : ℕ) :
    (∑ q ∈ range (n + 1), (n.choose q : ℚ) * (q.choose j : ℚ)) =
      (n.choose j : ℚ) * 2 ^ (n - j) := by
  by_cases h : j ≤ n
  · have hn : n + 1 = j + (n - j + 1) := by omega
    rw [hn, sum_range_add]
    have hz : (∑ q ∈ range j, (n.choose q : ℚ) * (q.choose j : ℚ)) = 0 := by
      apply sum_eq_zero
      intro q hq
      simp [Nat.choose_eq_zero_of_lt (mem_range.mp hq)]
    rw [hz, zero_add]
    have ht : (∑ q ∈ range (n - j + 1),
        (n.choose (j + q) : ℚ) * ((j + q).choose j : ℚ)) =
        (n.choose j : ℚ) * ∑ q ∈ range (n - j + 1), ((n - j).choose q : ℚ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro q _
      have hm := Nat.choose_mul (n := n) (k := j + q) (s := j) (by omega)
      simpa only [Nat.add_sub_cancel_left, Nat.cast_mul] using
        congrArg (fun a : ℕ => (a : ℚ)) hm
    rw [ht]
    have hs := congrArg (fun a : ℕ => (a : ℚ)) (Nat.sum_range_choose (n - j))
    push_cast at hs
    rw [hs]
  · have hn : n < j := by omega
    rw [Nat.choose_eq_zero_of_lt hn]
    simp only [Nat.cast_zero, zero_mul]
    apply sum_eq_zero
    intro q hq
    simp [Nat.choose_eq_zero_of_lt (by have := mem_range.mp hq; omega : q < j)]

private theorem binomial_moment_succ (n j : ℕ) :
    (∑ q ∈ range (n + 1), (n.choose q : ℚ) * ((q + 1).choose (j + 1) : ℚ)) =
      (n.choose (j + 1) : ℚ) * 2 ^ (n - (j + 1)) +
        (n.choose j : ℚ) * 2 ^ (n - j) := by
  simp only [Nat.choose_succ_succ, Nat.cast_add, mul_add, sum_add_distrib]
  rw [binomial_moment, binomial_moment]
  ring

private def coefficient (n j : ℕ) : ℚ :=
  ∑ q ∈ range (n + 1), (n.choose q : ℚ) * ((Ring.choose ((q : ℤ) - 1) j : ℤ) : ℚ)

private theorem adjacent_coefficients (n j : ℕ) :
    coefficient n (j + 1) + coefficient (n + 1) j =
      ∑ q ∈ range (n + 1), (n.choose q : ℚ) * ((q + 1).choose (j + 1) : ℚ) := by
  unfold coefficient
  rw [Finset.sum_choose_succ_mul
    (fun q _ => ((Ring.choose ((q : ℤ) - 1) j : ℤ) : ℚ)) n]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  have h₁ := Ring.choose_succ_succ ((q : ℤ) - 1) j
  have h₂ := Ring.choose_succ_succ (q : ℤ) j
  simp only [sub_add_cancel] at h₁
  have h₃ : Ring.choose ((q : ℤ) - 1) (j + 1) +
      Ring.choose ((q : ℤ) - 1) j + Ring.choose (q : ℤ) j =
      ((q + 1).choose (j + 1) : ℤ) := by
    rw [add_comm (Ring.choose ((q : ℤ) - 1) (j + 1)), ← h₁,
      add_comm (Ring.choose (q : ℤ) (j + 1)), ← h₂]
    simpa only [Nat.cast_add, Nat.cast_one] using Ring.choose_natCast (R := ℤ) (q + 1) (j + 1)
  have h₄ := congrArg (fun a : ℤ => (a : ℚ)) h₃
  push_cast at h₄
  rw [← h₄]
  ring

private theorem choose_weighted_power (n j : ℕ) :
    (n.choose j : ℚ) * 2 ^ (n - j) =
      (n.choose j : ℚ) * 2 ^ ((n : ℤ) - j) := by
  by_cases h : j ≤ n
  · rw [← zpow_natCast, Nat.cast_sub h]
  · simp [Nat.choose_eq_zero_of_lt (by omega : n < j)]

private theorem adjacent_coefficients_eq (n j : ℕ) :
    coefficient n (j + 1) + coefficient (n + 1) j =
      2 ^ ((n : ℤ) - (j + 1)) *
        ((n.choose (j + 1) : ℚ) + 2 * (n.choose j : ℚ)) := by
  rw [adjacent_coefficients, binomial_moment_succ,
    choose_weighted_power, choose_weighted_power]
  have hp : (2 : ℚ) ^ ((n : ℤ) - j) =
      (2 : ℚ) ^ ((n : ℤ) - (j + 1)) * 2 := by
    rw [show (n : ℤ) - j = (n : ℤ) - (j + 1) + 1 by omega,
      zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
    norm_num
  rw [hp]
  simp only [Nat.cast_add, Nat.cast_one]
  ring

private def kernel (m k j : ℕ) : ℚ :=
  (∏ t ∈ range j, ((m : ℚ) - k + j - t)) *
    extStirlingSecond (m + 1 : ℕ) ((m : ℤ) - k + j + 1)

private theorem count_expansion (m k p : ℕ) (hp : p ≤ k) :
    (anassasBelow m k p : ℚ) =
      ∑ j ∈ range (p + 1), kernel m k j *
        ((Ring.choose ((k : ℤ) - p - 1) j : ℤ) : ℚ) * ( (k - j).choose (k - p) : ℚ) := by
  have h := congrArg (fun z : ℤ => (z : ℚ)) (anassasBelow_eq_sum m k p hp)
  push_cast at h
  rw [h]
  apply sum_congr rfl
  intro j _
  simp only [kernel, Nat.cast_add, Nat.cast_one]
  ring

private theorem total_expansion (m k : ℕ) :
    (∑ p ∈ range (k + 1), (anassasBelow m k p : ℚ)) =
      ∑ j ∈ range (k + 1), kernel m k j * coefficient (k - j) j := by
  calc
    _ = ∑ p ∈ range (k + 1), ∑ j ∈ range (k + 1), kernel m k j *
        ((Ring.choose ((k : ℤ) - p - 1) j : ℤ) : ℚ) *
          ((k - j).choose (k - p) : ℚ) := by
      apply sum_congr rfl
      intro p hp
      rw [count_expansion m k p (by have := mem_range.mp hp; omega)]
      apply sum_subset (range_subset_range.mpr (by have := mem_range.mp hp; omega))
      intro j hj hjp
      have hjk := mem_range.mp hj
      have hpj : p < j := by simp only [mem_range] at hjp; omega
      simp [Nat.choose_eq_zero_of_lt (by omega : k - j < k - p)]
    _ = ∑ j ∈ range (k + 1), ∑ p ∈ range (k + 1), kernel m k j *
        ((Ring.choose ((k : ℤ) - p - 1) j : ℤ) : ℚ) *
          ((k - j).choose (k - p) : ℚ) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro j hj
      have hjk : j ≤ k := by have := mem_range.mp hj; omega
      rw [← sum_range_reflect _ (k + 1)]
      simp only [Nat.add_sub_cancel]
      have hreflect :
          (∑ p ∈ range (k + 1), kernel m k j *
            ((Ring.choose ((k : ℤ) - ((k - p : ℕ) : ℤ) - 1) j : ℤ) : ℚ) *
              ((k - j).choose (k - (k - p)) : ℚ)) =
          ∑ p ∈ range (k + 1), kernel m k j *
            ((Ring.choose ((p : ℤ) - 1) j : ℤ) : ℚ) * ((k - j).choose p : ℚ) := by
        apply sum_congr rfl
        intro p hp
        have hpk : p ≤ k := by have := mem_range.mp hp; omega
        rw [Nat.cast_sub hpk, Nat.sub_sub_self hpk]
        rw [show (k : ℤ) - ((k : ℤ) - p) - 1 = (p : ℤ) - 1 by ring]
      rw [hreflect]
      have hshort :
          (∑ p ∈ range (k - j + 1), kernel m k j *
            ((Ring.choose ((p : ℤ) - 1) j : ℤ) : ℚ) * ((k - j).choose p : ℚ)) =
          ∑ p ∈ range (k + 1), kernel m k j *
            ((Ring.choose ((p : ℤ) - 1) j : ℤ) : ℚ) * ((k - j).choose p : ℚ) := by
        apply sum_subset (range_subset_range.mpr (by omega))
        intro p _ hp
        have hpp : k - j < p := by simp only [mem_range] at hp; omega
        simp [Nat.choose_eq_zero_of_lt hpp]
      rw [← hshort]
      simp only [coefficient, mul_sum]
      apply sum_congr rfl
      intro p _
      ring

private def rowKernel (m k j : ℕ) : ℚ :=
  (∏ t ∈ range j, ((m : ℚ) - k + j - t)) *
    extStirlingSecond m ((m : ℤ) - k + j)

private theorem kernel_bridge (m k j : ℕ) :
    kernel m k j = rowKernel m k j + rowKernel m k (j + 1) := by
  have hs (d : ℤ) : (extStirlingSecond (m + 1 : ℕ) (d + 1) : ℚ) =
      (d + 1 : ℤ) * (extStirlingSecond m (d + 1) : ℚ) + extStirlingSecond m d := by
    by_cases hd : 0 ≤ d
    · lift d to ℕ using hd
      simp only [← Nat.cast_succ, extStirlingSecond_natCast,
        Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
        Int.cast_natCast]
    · have hd' : d < 0 := by omega
      rcases eq_or_lt_of_le (by omega : d + 1 ≤ 0) with h | h
      · rw [h]
        simp [extStirlingSecond, not_le.mpr hd']
      · simp [extStirlingSecond, not_le.mpr hd', not_le.mpr h]
  have hf : (∏ t ∈ range (j + 1), ((m : ℚ) - k + (j + 1) - t)) =
      ((m : ℚ) - k + j + 1) * ∏ t ∈ range j, ((m : ℚ) - k + j - t) := by
    rw [prod_range_succ']
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero]
    rw [mul_comm]
    congr 1
    · ring
    · apply prod_congr rfl
      intro t _
      ring
  simp only [kernel, rowKernel, Nat.cast_add, Nat.cast_one] at hf ⊢
  rw [hf]
  have h := hs ((m : ℤ) - k + j)
  push_cast at h
  rw [h]
  ring_nf

private theorem rowKernel_last (m k : ℕ) : rowKernel m k (k + 1) = 0 := by
  have hi : (m : ℤ) - k + (k + 1) = m + 1 := by omega
  simp only [rowKernel, Nat.cast_add, Nat.cast_one, hi]
  have hz : extStirlingSecond (m : ℤ) ((m + 1 : ℕ) : ℤ) = 0 := by
    rw [extStirlingSecond_natCast]
    exact Nat.stirlingSecond_eq_zero_of_lt (by omega)
  simp only [Nat.cast_add, Nat.cast_one] at hz
  rw [hz]
  simp

private def totalCoefficient (k j : ℕ) : ℚ :=
  if j = 0 then coefficient k 0
  else coefficient (k - j) j + coefficient (k - j + 1) (j - 1)

private theorem total_row_expansion (m k : ℕ) :
    (∑ p ∈ range (k + 1), (anassasBelow m k p : ℚ)) =
      ∑ j ∈ range (k + 1), rowKernel m k j * totalCoefficient k j := by
  rw [total_expansion]
  simp_rw [kernel_bridge, add_mul]
  rw [sum_add_distrib]
  have hshift : (∑ j ∈ range (k + 1), rowKernel m k (j + 1) * coefficient (k - j) j) =
      ∑ j ∈ range k, rowKernel m k (j + 1) * coefficient (k - j) j := by
    rw [sum_range_succ, rowKernel_last, zero_mul, add_zero]
  rw [hshift, sum_range_succ' (fun j => rowKernel m k j * coefficient (k - j) j),
    sum_range_succ' (fun j => rowKernel m k j * totalCoefficient k j)]
  simp only [totalCoefficient, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
    ite_false, Nat.add_sub_cancel, ite_true, Nat.sub_zero]
  rw [show (∑ j ∈ range k, rowKernel m k (j + 1) * coefficient (k - (j + 1)) (j + 1)) +
      rowKernel m k 0 * coefficient k 0 +
      (∑ j ∈ range k, rowKernel m k (j + 1) * coefficient (k - j) j) =
      (∑ j ∈ range k, rowKernel m k (j + 1) * coefficient (k - (j + 1)) (j + 1)) +
      (∑ j ∈ range k, rowKernel m k (j + 1) * coefficient (k - j) j) +
      rowKernel m k 0 * coefficient k 0 by ring]
  rw [← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hsub : k - (j + 1) + 1 = k - j := by have := mem_range.mp hj; omega
  rw [hsub]
  ring

private theorem totalCoefficient_eq (k j : ℕ) (hj : j ≤ k) :
    totalCoefficient k j = (2 : ℚ) ^ ((k : ℤ) - 2 * j) *
      ((if j = 0 then 0 else ((k - j).choose (j - 1) : ℚ)) +
        ((k - j + 1).choose j : ℚ)) := by
  cases j with
  | zero =>
    simp only [totalCoefficient, ite_true, coefficient, Ring.choose_zero_right,
      Int.cast_one, mul_one, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
      Nat.cast_zero, mul_zero, sub_zero, zero_add, mul_one]
    have h := congrArg (fun a : ℕ => (a : ℚ)) (Nat.sum_range_choose k)
    push_cast at h
    simpa only [zpow_natCast] using h
  | succ j =>
    simp only [totalCoefficient, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
    rw [adjacent_coefficients_eq]
    have hp : ((k - (j + 1) : ℕ) : ℤ) - (j + 1) = (k : ℤ) - 2 * (j + 1) := by
      rw [Nat.cast_sub hj]
      push_cast
      ring
    simp only [Nat.cast_add, Nat.cast_one] at hp ⊢
    rw [hp, Nat.choose_succ_succ]
    push_cast
    ring

/-- **Total number of nonattacking anassas on the square board.** For natural numbers $m$ and
$k$ and each $p$, let $A_S(m, k, p)$ be the number of nonattacking placements of $k$ anassas on
the square board $[1, m]^2$ with exactly $p$ of them strictly below the main diagonal, that is,
the number of $k$-element sets of squares $(i, j) \in [1, m]^2$ in which no two squares have
the same $i$ or the same $i - j$ and exactly $p$ squares satisfy $j < i$. Then, in $\mathbb{Q}$,
$$
\sum_{p=0}^{k} A_S(m, k, p) = \sum_{j=0}^{\lceil k/2 \rceil} (m-k+j)_j
\left\{ {m \atop m-k+j} \right\} 2^{k-2j} \left( \binom{k-j}{j-1} + \binom{k-j+1}{j} \right),
$$
where $(x)_j = x(x-1) \cdots (x-j+1)$ is the falling factorial, $\binom{k-j}{-1} = 0$, the power
$2^{k-2j}$ has an integer exponent, and $\left\{ {n \atop i} \right\}$ is Knuth's extension of
the Stirling numbers of the second kind to integer arguments; since $m \ge 0$, here it is the
ordinary Stirling number when $m - k + j \ge 0$ and $0$ otherwise.

Source: Eder G. Santos, *Counting Nonattacking Chess Piece Placements: Bishops and Anassas*,
Journal of Integer Sequences 28 (2025), Article 25.8.6, Theorem 13 (`jis-2025-25.8.6-thm-13`). -/
public theorem sum_anassasBelow_eq (m k : ℕ) :
    (∑ p ∈ range (k + 1), (anassasBelow m k p : ℚ)) =
      ∑ j ∈ range ((k + 1) / 2 + 1),
        (∏ t ∈ range j, ((m : ℚ) - k + j - t)) * extStirlingSecond m ((m : ℤ) - k + j) *
          (2 : ℚ) ^ ((k : ℤ) - 2 * j) *
          ((if j = 0 then 0 else ((k - j).choose (j - 1) : ℚ)) + ((k - j + 1).choose j : ℚ))
    := by
  rw [total_row_expansion]
  have h : (∑ j ∈ range (k + 1), rowKernel m k j * totalCoefficient k j) =
      ∑ j ∈ range (k + 1),
        (∏ t ∈ range j, ((m : ℚ) - k + j - t)) * extStirlingSecond m ((m : ℤ) - k + j) *
          (2 : ℚ) ^ ((k : ℤ) - 2 * j) *
          ((if j = 0 then 0 else ((k - j).choose (j - 1) : ℚ)) +
            ((k - j + 1).choose j : ℚ)) := by
    apply sum_congr rfl
    intro j hj
    rw [totalCoefficient_eq k j (by have := mem_range.mp hj; omega)]
    simp only [rowKernel]
    ring
  rw [h]
  symm
  apply sum_subset (range_subset_range.mpr (by omega))
  intro j hj hjo
  have hjk : j ≤ k := by have := mem_range.mp hj; omega
  have hlarge : (k + 1) / 2 < j := by simp only [mem_range] at hjo; omega
  have h₁ : k - j < j - 1 := by omega
  have h₂ : k - j + 1 < j := by omega
  simp [Nat.choose_eq_zero_of_lt h₁, Nat.choose_eq_zero_of_lt h₂]


end MetaMathlibExt
