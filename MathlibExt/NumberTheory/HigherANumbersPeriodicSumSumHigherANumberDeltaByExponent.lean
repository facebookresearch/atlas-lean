/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.HigherANumbersDeltaDigitCriterion
import Mathlib.Algebra.Order.Floor.Semifield


/-!
# Splitting sums of the higher `a`-number indicator by powers of a prime

For prime `p`, `d ∣ p - 1`, rational `x ≥ 1`, and natural `n`, the sum of `δ` through
`⌊p ^ n / x⌋₊` splits into the sums over indices not divisible by `p` at each exponent.
Replacing each filtered sum by the corresponding sum of `δ₀` gives the second equality.

Source: Jeremy Booher, Jack Hsieh, Rakesh Rivera, Vincent Tran, James Upton, and Carol Wu,
*Higher a-Numbers in `ℤ_p`-Towers via Counting Lattice Points*, INTEGERS 26 (2026), Article A78,
Lemma 8 (`integers-2026-A78-lem-8`).
-/

open Finset

namespace MetaMathlibExt

private lemma sum_Icc_split_multiples (p N : ℕ) (hp : 0 < p) (f : ℕ → ℕ)
    (hf : ∀ i, f (p * i) = f i) :
    ∑ i ∈ Icc 1 N, f i =
      (∑ i ∈ Icc 1 (N / p), f i) + ∑ i ∈ (Icc 1 N).filter (fun i => ¬ p ∣ i), f i := by
  have hdiv : (∑ i ∈ Icc 1 (N / p), f i) =
      ∑ i ∈ (Icc 1 N).filter (fun i => p ∣ i), f i := by
    refine sum_bij (fun i _ => p * i) ?_ ?_ ?_ ?_
    · intro i hi
      obtain ⟨hi₁, hi₂⟩ := mem_Icc.mp hi
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp hi₁, ?_⟩, dvd_mul_right p i⟩
      simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp).mp hi₂
    · intro i hi j hj hij
      exact Nat.mul_left_cancel hp hij
    · intro j hj
      obtain ⟨hj, k, rfl⟩ := mem_filter.mp hj
      obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp hj
      have hk : 1 ≤ k := by
        by_contra h
        have : k = 0 := by omega
        simp [this] at hj₁
      refine ⟨k, mem_Icc.mpr ⟨hk, ?_⟩, rfl⟩
      exact (Nat.le_div_iff_mul_le hp).mpr (by simpa only [Nat.mul_comm] using hj₂)
    · intro i hi
      exact (hf i).symm
  rw [hdiv]
  exact (sum_filter_add_sum_filter_not (Icc 1 N) (fun i => p ∣ i) f).symm

/-- **Splitting the sum of $\delta$ by powers of $p$.** Let $p$ be a prime, $d$ a natural number
dividing $p - 1$, $x \ge 1$ a rational number and $n$ a natural number. With $\tau = (p + 1)/d$,
let $\delta(i)$ be $0$ if the sequence of base-$p$ digits of $\tau i$ at $p^0, p^1, p^2, \ldots$
is lexicographically larger than its sequence of digits at $p^{-1}, p^{-2}, \ldots$, and $1$
otherwise, and let $\delta_0(i)$ be $0$ if $p \mid i$ and $\delta(i)$ otherwise. Then
$$
\sum_{i=1}^{\lfloor x^{-1} p^n \rfloor} \delta(i) =
\sum_{e=0}^{n} \sum_{1 \le i \le \lfloor x^{-1} p^e \rfloor, p \nmid i} \delta(i) =
\sum_{e=0}^{n} \sum_{i=1}^{\lfloor x^{-1} p^e \rfloor} \delta_0(i).
$$

Source: Jeremy Booher, Jack Hsieh, Rakesh Rivera, Vincent Tran, James Upton, and Carol Wu,
*Higher a-Numbers in `ℤ_p`-Towers via Counting Lattice Points*, INTEGERS 26 (2026), Article A78,
Lemma 8 (`integers-2026-A78-lem-8`). -/
public theorem sum_higherANumberDelta_by_exponent (p d : ℕ) [Fact p.Prime]
    (hd : d ∣ p - 1) {x : ℚ} (hx : 1 ≤ x) (n : ℕ) :
    ∑ i ∈ Icc 1 ⌊(p : ℚ) ^ n / x⌋₊, higherANumberDelta p d i =
        ∑ e ∈ range (n + 1), ∑ i ∈ (Icc 1 ⌊(p : ℚ) ^ e / x⌋₊).filter (fun i => ¬ p ∣ i),
          higherANumberDelta p d i ∧
      ∑ e ∈ range (n + 1), ∑ i ∈ (Icc 1 ⌊(p : ℚ) ^ e / x⌋₊).filter (fun i => ¬ p ∣ i),
          higherANumberDelta p d i =
        ∑ e ∈ range (n + 1), ∑ i ∈ Icc 1 ⌊(p : ℚ) ^ e / x⌋₊, higherANumberDeltaZero p d i
    := by
  have hp : p.Prime := Fact.out
  have hx₀ : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hmul (i : ℕ) : higherANumberDelta p d (p * i) = higherANumberDelta p d i := by
    simpa only [pow_one] using (higherANumberDelta_periodicity p d hd).1 i 1
  constructor
  · induction n with
    | zero =>
      simp only [pow_zero, Nat.zero_add, sum_range_one]
      apply sum_congr
      · symm
        apply filter_eq_self.mpr
        intro i hi
        obtain ⟨hi₁, hi₂⟩ := mem_Icc.mp hi
        have hbound : ⌊(1 : ℚ) / x⌋₊ ≤ 1 :=
          Nat.floor_le_of_le ((div_le_one hx₀).mpr hx)
        intro hpi
        have := Nat.le_of_dvd hi₁ hpi
        have := hp.two_le
        omega
      · intro i hi
        rfl
    | succ n ih =>
      have hfloor : ⌊(p : ℚ) ^ (n + 1) / x⌋₊ / p = ⌊(p : ℚ) ^ n / x⌋₊ := by
        rw [← Nat.floor_div_natCast, pow_succ, mul_div_right_comm,
          mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hp.ne_zero)]
      rw [sum_range_succ _ (n + 1), sum_Icc_split_multiples p _ hp.pos _ hmul, hfloor, ih]
  · apply sum_congr rfl
    intro e he
    rw [sum_filter]
    apply sum_congr rfl
    intro i hi
    by_cases hpi : p ∣ i
    · simp only [hpi, not_true_eq_false, ite_false, higherANumberDeltaZero_eq_zero_of_dvd hpi]
    · simp only [hpi, not_false_eq_true, ite_true, higherANumberDeltaZero_eq_of_not_dvd hpi]

end MetaMathlibExt
