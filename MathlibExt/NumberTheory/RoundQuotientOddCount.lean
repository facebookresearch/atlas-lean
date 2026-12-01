/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Rat.Floor
public import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Ring.GeomSum

/-!
# Odd terms in the rounded quotient sequence

The alternating sum of the thresholds reached by a rounded quotient is its oddness indicator.
Summing over denominators first counts how many rounded quotients reach each threshold.
At the first threshold all `n` denominators contribute, whereas the first floor term is `2 * n`.
This accounts for the correction `-n`.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Rounding sequence parity count.** For a natural number $n$, the rounding sequence parity
count $\mathcal R_n$ is the number of integers $k$ with $1 \le k \le n$ for which the nearest
integer to $n/k$ is odd, where half-integers are rounded up: the nearest integer to a rational
number $x$ is taken to be $\lfloor x + 1/2 \rfloor$.

Rounding half-integers up is the paper's convention for $\mathrm{nint}$.

Source: Nicholas Dent and Caleb M. Shor, *On Residues of Rounded Shifted
Fractions with a Common Numerator*, Journal of Integer Sequences 27 (2024),
Article 24.2.5, Section 1 (definition of `𝓡_n` and the footnote on `nint`). -/
public def roundQuotientOddCount (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun k : ℕ => Odd (round ((n : ℚ) / (k : ℚ))))).card

/-- **The rounding sequence parity count at $10$.** The number $\mathcal{R}_{10}$ of integers $k$
with $1 \le k \le 10$ for which the nearest integer to $10/k$ (half-integers rounded up) is odd
equals $7$.

Source: Nicholas Dent and Caleb M. Shor, *On Residues of Rounded Shifted
Fractions with a Common Numerator*, Journal of Integer Sequences 27 (2024),
Article 24.2.5, Figure 1. -/
public theorem roundQuotientOddCount_ten : roundQuotientOddCount 10 = 7 := by
  decide +kernel

namespace roundQuotientOddCount_eq_alternating_sum

open Finset

private theorem round_div_eq (n k : ℕ) :
    round ((n : ℚ) / k) = (((2 * n / k + 1) / 2 : ℕ) : ℤ) := by
  have h : 2 * ((n : ℚ) / k) = ((2 * n : ℕ) : ℚ) / k := by
    simp [mul_div_assoc]
  rw [round_eq_div, h, Rat.floor_natCast_div_natCast]
  push_cast
  rfl

private theorem sum_thresholds {q n : ℕ} (hq : q ≤ n) :
    (∑ d ∈ Icc 1 n, if d ≤ q then (-1 : ℤ) ^ (d + 1) else 0) =
      if Odd q then 1 else 0 := by
  have hs : (Icc 1 n).filter (· ≤ q) = Icc 1 q := by
    ext d
    simp only [mem_filter, mem_Icc]
    omega
  rw [← sum_filter, hs, ← Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range]
  simp [Nat.add_comm 1, pow_succ, ← Nat.not_even_iff_odd]

private theorem threshold_set (n d : ℕ) (hd : 1 ≤ d) :
    ((Icc 1 n).filter fun k => d ≤ (2 * n / k + 1) / 2) =
      Icc 1 (min n (2 * n / (2 * d - 1))) := by
  ext k
  simp only [mem_filter, mem_Icc, le_min_iff]
  by_cases hk : 0 < k
  · rw [Nat.le_div_iff_mul_le (by omega : 0 < 2 * d - 1),
      Nat.mul_comm k (2 * d - 1), ← Nat.le_div_iff_mul_le hk]
    omega
  · omega

end roundQuotientOddCount_eq_alternating_sum

open roundQuotientOddCount_eq_alternating_sum Finset in
/-- **Alternating-sum formula for the rounding sequence parity count.** For every natural
number $n$, the rounding sequence parity count $\mathcal{R}_n$ satisfies
$\mathcal{R}_n = -n + \sum_{d=1}^{n} (-1)^{d+1} \lfloor 2n/(2d-1) \rfloor$.

Source: Nicholas Dent and Caleb M. Shor, *On Residues of Rounded Shifted
Fractions with a Common Numerator*, Journal of Integer Sequences 27 (2024),
Article 24.2.5, Proposition 14 (`jis-2024-24.2.5-prop-14`). -/
public theorem roundQuotientOddCount_eq_alternating_sum (n : ℕ) :
    (roundQuotientOddCount n : ℤ) =
      -n + ∑ d ∈ Finset.Icc 1 n, ((2 * n / (2 * d - 1) : ℕ) : ℤ) * (-1) ^ (d + 1) := by
  let q (k : ℕ) := (2 * n / k + 1) / 2
  have hq (k : ℕ) : q k ≤ n := by
    dsimp [q]
    have := Nat.div_le_self (2 * n) k
    omega
  calc
    (roundQuotientOddCount n : ℤ) = ∑ k ∈ Icc 1 n, (if Odd (q k) then 1 else 0) := by
      simp only [roundQuotientOddCount, round_div_eq, Int.odd_natCast, q, sum_boole]
    _ = ∑ d ∈ Icc 1 n, ∑ k ∈ Icc 1 n, if d ≤ q k then (-1 : ℤ) ^ (d + 1) else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun k _ => (sum_thresholds (hq k)).symm
    _ = ∑ d ∈ Icc 1 n, (min n (2 * n / (2 * d - 1)) : ℕ) * (-1 : ℤ) ^ (d + 1) := by
      refine sum_congr rfl fun d hd => ?_
      rw [← sum_filter, sum_const, threshold_set n d (mem_Icc.mp hd).1]
      simp
    _ = _ := by
      cases n with
      | zero => simp
      | succ n =>
        have hsplit : Icc 1 (n + 1) = insert 1 (Icc 2 (n + 1)) :=
          (insert_Icc_succ_left_eq_Icc (Nat.succ_le_succ (Nat.zero_le n))).symm
        have hone : (1 : ℕ) ∉ Icc 2 (n + 1) := by simp
        rw [hsplit, sum_insert hone, sum_insert hone]
        have hmin (d : ℕ) (hd : d ∈ Icc 2 (n + 1)) :
            min (n + 1) (2 * (n + 1) / (2 * d - 1)) = 2 * (n + 1) / (2 * d - 1) := by
          apply min_eq_right
          apply Nat.div_le_of_le_mul
          have hd₂ := (mem_Icc.mp hd).1
          exact Nat.mul_le_mul_right _ (by omega)
        rw [sum_congr rfl (fun d hd => by rw [hmin d hd])]
        simp
        ring

/-!
## Divisor-sum formula

For a natural number `n`, grouping the alternating floor sum by multiples of each odd
integer gives the sum of divisor-count differences up to `2 * n`, with the same correction `-n`.
The case `n = 0` has empty sums on both sides.

## References

* Nicholas Dent and Caleb M. Shor, *On Residues of Rounded Shifted Fractions with a Common
  Numerator*, Journal of Integer Sequences **27** (2024), Article 24.2.5, pp. 1–39:
  Section 1 (pp. 1–2), Figure 1 (p. 2), Proposition 14 (p. 10), and Lemma 15 (pp. 11–12).
  https://cs.uwaterloo.ca/journals/JIS/VOL27/Shor/shor3.pdf
-/

open Finset in
/-- **Divisor-sum formula for the rounding sequence parity count.** For a positive integer $k$
and $r \in \{1, 3\}$, let $d_{r,4}(k)$ be the number of positive divisors of $k$ congruent to
$r$ modulo $4$. Then for every natural number $n$, the rounding sequence parity count
$\mathcal{R}_n$ satisfies $\mathcal{R}_n = -n + \sum_{k=1}^{2n} (d_{1,4}(k) - d_{3,4}(k))$.

Source: Nicholas Dent and Caleb M. Shor, *On Residues of Rounded Shifted
Fractions with a Common Numerator*, Journal of Integer Sequences 27 (2024),
Article 24.2.5, Lemma 15 (`jis-2024-24.2.5-lem-15`). -/
public theorem roundQuotientOddCount_eq_sum_divisor_difference (n : ℕ) :
    (roundQuotientOddCount n : ℤ) =
      -n + ∑ k ∈ Finset.Icc 1 (2 * n),
        (((k.divisors.filter (fun d : ℕ => d % 4 = 1)).card : ℤ) -
          (k.divisors.filter (fun d : ℕ => d % 4 = 3)).card) := by
  rw [roundQuotientOddCount_eq_alternating_sum]
  congr 1
  let d (i : ℕ) := 2 * i - 1
  let w (a : ℕ) : ℤ := if a % 4 = 1 then 1 else -1
  let s : Finset (Σ _ : ℕ, ℕ) := (Icc 1 n).sigma fun i => Icc 1 (2 * n / d i)
  let t : Finset (Σ _ : ℕ, ℕ) := (Icc 1 (2 * n)).sigma fun k => k.divisors.filter (· % 2 = 1)
  have hleft : (∑ i ∈ Icc 1 n, ((2 * n / (2 * i - 1) : ℕ) : ℤ) * (-1) ^ (i + 1)) =
      ∑ p ∈ s, (-1 : ℤ) ^ (p.1 + 1) := by
    rw [sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    simp [d, sum_const, Nat.card_Icc]
  have hright : (∑ p ∈ t, w p.2) = ∑ k ∈ Icc 1 (2 * n),
      (((k.divisors.filter (· % 4 = 1)).card : ℤ) - (k.divisors.filter (· % 4 = 3)).card) := by
    rw [sum_sigma]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_filter, ← sum_boole (· % 4 = 1), ← sum_boole (· % 4 = 3), ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    dsimp [w]
    split_ifs <;> omega
  rw [hleft, ← hright]
  -- A multiple indexed by `(i, q)` gives the odd divisor `2 * i - 1` of `(2 * i - 1) * q`.
  refine sum_nbij (fun p => ⟨d p.1 * p.2, d p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i, q⟩ hp
    obtain ⟨hi, hq⟩ := mem_sigma.mp hp
    change i ∈ Icc 1 n at hi
    change q ∈ Icc 1 (2 * n / d i) at hq
    have hi₁ := (mem_Icc.mp hi).1
    obtain ⟨hq₁, hq₂⟩ := mem_Icc.mp hq
    have hd : 0 < d i := by dsimp [d]; omega
    have hpos : 0 < d i * q := Nat.mul_pos hd hq₁
    have hle : d i * q ≤ 2 * n := by
      simpa only [Nat.mul_comm q (d i)] using (Nat.le_div_iff_mul_le hd).mp hq₂
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hpos, hle⟩,
      mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, hpos.ne'⟩, by dsimp [d]; omega⟩⟩
  · rintro ⟨i, q⟩ hp ⟨j, r⟩ hr he
    have hi : 1 ≤ i := (mem_Icc.mp (mem_sigma.mp hp).1).1
    have hj : 1 ≤ j := (mem_Icc.mp (mem_sigma.mp hr).1).1
    have hd : d i = d j := congrArg (fun p : Σ _ : ℕ, ℕ => p.2) he
    have hij : i = j := by dsimp [d] at hd; omega
    subst j
    have hdpos : 0 < d i := by dsimp [d]; omega
    have hprod : d i * q = d i * r := congrArg Sigma.fst he
    have hqr := Nat.eq_of_mul_eq_mul_left hdpos hprod
    subst r
    rfl
  · rintro ⟨k, a⟩ hp
    obtain ⟨hk, ha⟩ := mem_sigma.mp hp
    change k ∈ Icc 1 (2 * n) at hk
    change a ∈ k.divisors.filter (· % 2 = 1) at ha
    obtain ⟨hdiv, hodd⟩ := mem_filter.mp ha
    obtain ⟨hk₁, hk₂⟩ := mem_Icc.mp hk
    obtain ⟨q, hq⟩ := Nat.dvd_of_mem_divisors hdiv
    have hale := Nat.divisor_le hdiv
    have hpos : 0 < a := Nat.pos_of_mem_divisors hdiv
    have hd : d (a / 2 + 1) = a := by dsimp [d]; omega
    have hq₁ : 1 ≤ q := by
      by_contra! h
      have hzero : q = 0 := by omega
      simp [hzero] at hq
      omega
    have hi : a / 2 + 1 ∈ Icc 1 n := mem_Icc.mpr ⟨by omega, by omega⟩
    refine ⟨⟨a / 2 + 1, q⟩, mem_sigma.mpr ⟨hi, ?_⟩, ?_⟩
    · change q ∈ Icc 1 (2 * n / d (a / 2 + 1))
      rw [mem_Icc, hd]
      exact ⟨hq₁, (Nat.le_div_iff_mul_le hpos).mpr (by simpa only [Nat.mul_comm q a, ← hq])⟩
    · change (⟨d (a / 2 + 1) * q, d (a / 2 + 1)⟩ : Σ _ : ℕ, ℕ) = ⟨k, a⟩
      rw [hd, ← hq]
  · rintro ⟨i, q⟩ hp
    have hi : 1 ≤ i := (mem_Icc.mp (mem_sigma.mp hp).1).1
    change (-1 : ℤ) ^ (i + 1) = w (d i)
    dsimp [w, d]
    by_cases he : (i + 1) % 2 = 0
    · rw [(Nat.even_iff.mpr he).neg_one_pow, ite_eq_left (by omega)]
    · rw [(Nat.odd_iff.mpr (by omega : (i + 1) % 2 = 1)).neg_one_pow,
        ite_eq_right (by omega)]

end

end MetaMathlibExt
