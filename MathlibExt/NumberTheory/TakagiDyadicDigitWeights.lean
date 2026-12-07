/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.TakagiFunction
public import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.TakagiDyadicLevelSum

/-!
# Dyadic Takagi values as binary digit-weight sums

For natural numbers `k` and `r` with `r < 2 ^ k`, the Takagi value at `r / 2 ^ k` is a
weighted sum of the lower `k` binary digits of `2 ^ k + r`, divided by `2 ^ k`. The
weight of each digit uses the number of ones at or above its position. Reordering the
signed-digit sum puts all contributions of the same bit together.

## References

* Laura Monroe, *Takagi Function Identities on Dyadic Rationals*, Journal of Integer Sequences
  27 (2024), Article 24.2.7, pp. 1–14, Notation 1 and Theorems 25 and 27. The proof here
  reorders the signed-digit formula from Theorem 25 (`takagi_dyadic_eq_sum_dcLevelDNodes`
  in `TakagiDyadicLevelSum`), rather than using the D-node digit-weight formula of Theorem 22.
-/

namespace MetaMathlibExt

open Finset

-- The residue contains exactly the bits below the modulus's exponent.
private theorem mod_two_pow_eq_sum (n i : ℕ) :
    n % 2 ^ i = ∑ j ∈ range i, 2 ^ j * (n / 2 ^ j % 2) := by
  induction i with
  | zero => simp [Nat.mod_one]
  | succ i ih => rw [pow_succ, Nat.mod_mul, ih, sum_range_succ]

-- Read the digits of the quotient, translating each index by the number of discarded bits.
private theorem digitWeight_eq_suffix (n k j : ℕ) (hj : j ≤ k)
    (hlo : 2 ^ k ≤ n) (hhi : n < 2 ^ (k + 1)) :
    (Nat.digits 2 (n / 2 ^ j)).sum = ∑ i ∈ Icc j k, n / 2 ^ i % 2 := by
  have hqlo : 2 ^ (k - j) ≤ n / 2 ^ j :=
    (Nat.le_div_iff_mul_le (Nat.two_pow_pos j)).2 (by rwa [← pow_add, Nat.sub_add_cancel hj])
  have hqhi : n / 2 ^ j < 2 ^ (k - j + 1) :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos j)).2
      (by rwa [← pow_add, show k - j + 1 + j = k + 1 by omega])
  have hq : n / 2 ^ j ≠ 0 := (Nat.two_pow_pos (k - j)).trans_le hqlo |>.ne'
  have hlen : (Nat.digits 2 (n / 2 ^ j)).length = k + 1 - j := by
    rw [Nat.length_digits 2 _ one_lt_two hq, Nat.log_eq_of_pow_le_of_lt_pow hqlo hqhi]
    omega
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, ← hlen, ← Fin.sum_univ_getElem,
    ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ ↦ ?_
  calc
    _ = (Nat.digits 2 (n / 2 ^ j)).getD i 0 := by
      simp [List.getD_eq_getElem?_getD]
    _ = _ := by rw [Nat.getD_digits _ _ le_rfl, Nat.div_div_eq_div_mul, ← pow_add]

-- Once the remainders are expanded, each bit contributes to the signed terms above it.
private theorem signedSum_eq_digitSum (n k : ℕ) (htop : n / 2 ^ k = 1) :
    (∑ i ∈ range k, (((n / 2 ^ i % 2 : ℕ) : ℝ) * 2 ^ i +
      (-1) ^ (n / 2 ^ i % 2) * ((n % 2 ^ i : ℕ) : ℝ))) =
    ∑ j ∈ range k, 2 ^ j * ((n / 2 ^ j % 2 : ℕ) : ℝ) *
      ((k : ℝ) - j - 2 * ∑ i ∈ Icc j k, ((n / 2 ^ i % 2 : ℕ) : ℝ) + 4) := by
  let b (i : ℕ) : ℕ := n / 2 ^ i % 2
  let f (i : ℕ) : ℝ := 2 ^ i * (b i : ℝ)
  let w (i : ℕ) : ℝ := 1 - 2 * (b i : ℝ)
  have hsign (i : ℕ) : (-1 : ℝ) ^ b i = w i := by
    rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ i) with h | h <;> norm_num [w, b, h]
  have hrem (i : ℕ) : ((n % 2 ^ i : ℕ) : ℝ) = ∑ j ∈ range i, f j := by
    rw [mod_two_pow_eq_sum n i, Nat.cast_sum]
    simp [f, b]
  have hfirst (i : ℕ) : (b i : ℝ) * 2 ^ i = f i := mul_comm _ _
  have hswap : (∑ i ∈ range k, w i * ∑ j ∈ range i, f j) =
      ∑ j ∈ range k, f j * ∑ i ∈ Ico (j + 1) k, w i := by
    simpa only [Nat.Ico_zero_eq_range, mul_sum, mul_comm] using
      (sum_Ico_Ico_comm' 0 k fun j i ↦ f j * w i).symm
  change (∑ i ∈ range k, ((b i : ℝ) * 2 ^ i + (-1) ^ b i * ((n % 2 ^ i : ℕ) : ℝ))) =
    ∑ j ∈ range k, f j * ((k : ℝ) - j - 2 * ∑ i ∈ Icc j k, (b i : ℝ) + 4)
  simp_rw [hsign, hrem, hfirst]
  rw [sum_add_distrib, hswap, ← sum_add_distrib]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjk := mem_range.mp hj
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ j) with hj0 | hj1
  · have hzero : f j = 0 := by simp [f, b, hj0]
    simp [hzero]
  · have hjone : b j = 1 := hj1
    have htone : b k = 1 := by simp [b, htop]
    have hsuffix : (∑ i ∈ Icc j k, (b i : ℝ)) =
        1 + (∑ i ∈ Ico (j + 1) k, (b i : ℝ)) + 1 := by
      rw [← Ico_add_one_right_eq_Icc, sum_Ico_succ_top hjk.le,
        ← sum_Ico_consecutive (fun i ↦ (b i : ℝ)) (Nat.le_succ j) hjk]
      simp [hjone, htone]
    have hw : (∑ i ∈ Ico (j + 1) k, w i) =
        (k : ℝ) - j - 1 - 2 * (∑ i ∈ Ico (j + 1) k, (b i : ℝ)) := by
      simp only [w, sum_sub_distrib, ← mul_sum, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
        Nat.cast_sub hjk, Nat.cast_succ]
      ring
    rw [hw, hsuffix]
    ring

/-- **Takagi values at dyadic rationals from binary digits.** Let $k$ and $r$ be natural
numbers with $r < 2^k$ and put $n = 2^k + r$. Write $\tau(r, k-1)$ for the Takagi value of the
dyadic presentation $r/2^k$, write $n_j = \lfloor n/2^j \rfloor \bmod 2$ for the binary digit of
$n$ at position $j$, and write $s_1(m)$ for the number of ones in the binary expansion of $m$.
Then

$$\tau(r, k-1) = 2^{-k} \sum_{i=0}^{k-1} 2^i n_i (k - i - 2 \sum_{j=i}^{k} n_j + 4)$$

and

$$\tau(r, k-1) = 2^{-k} \sum_{i=0}^{k-1} 2^i n_i (k - i - 2 s_1(\lfloor n/2^i \rfloor) + 4).$$

The paper prints the inner sum as $\sum_{j=i}^{k} n_i$; it is read here as $\sum_{j=i}^{k} n_j$.

Source: Laura Monroe, *Takagi Function Identities on Dyadic Rationals*, Journal of Integer
Sequences 27 (2024), Article 24.2.7, Theorem 27 (`jis-2024-24.2.7-thm-27`). -/
public theorem takagi_dyadic_eq_sum_digit_weight (k r : ℕ) (hr : r < 2 ^ k) :
    takagiNewdef r ((k : ℤ) - 1) =
        (∑ i ∈ range k,
          2 ^ i * (((2 ^ k + r) / 2 ^ i % 2 : ℕ) : ℝ) *
            ((k : ℝ) - i - 2 * ∑ j ∈ Icc i k, (((2 ^ k + r) / 2 ^ j % 2 : ℕ) : ℝ) + 4)) /
          2 ^ k ∧
      takagiNewdef r ((k : ℤ) - 1) =
        (∑ i ∈ range k,
          2 ^ i * (((2 ^ k + r) / 2 ^ i % 2 : ℕ) : ℝ) *
            ((k : ℝ) - i - 2 * (Nat.digits 2 ((2 ^ k + r) / 2 ^ i)).sum + 4)) / 2 ^ k := by
  have hlo : 2 ^ k ≤ 2 ^ k + r := Nat.le_add_right _ _
  have hhi : 2 ^ k + r < 2 ^ (k + 1) := by rw [pow_succ]; omega
  have htop : (2 ^ k + r) / 2 ^ k = 1 := by
    rw [Nat.div_eq_iff (Nat.two_pow_pos k), one_mul]
    rw [pow_succ] at hhi
    omega
  have h := (takagi_dyadic_eq_sum_dcLevelDNodes k r hr).2.trans
    (congrArg (fun s : ℝ ↦ s / 2 ^ k) (signedSum_eq_digitSum (2 ^ k + r) k htop))
  refine ⟨h, h.trans (congrArg (fun s : ℝ ↦ s / 2 ^ k) ?_)⟩
  refine sum_congr rfl fun i hi ↦ ?_
  rw [digitWeight_eq_suffix _ _ _ (mem_range.mp hi).le hlo hhi, Nat.cast_sum]

end MetaMathlibExt
