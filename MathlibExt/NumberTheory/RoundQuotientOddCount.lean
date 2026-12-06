/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Rat.Floor
public import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Real.Pi.Leibniz
import MathlibExt.NumberTheory.AlternatingSumFloorDiv

/-!
# Odd terms in the rounded quotient sequence

The alternating sum of the thresholds reached by a rounded quotient is its oddness indicator.
Summing over denominators first counts how many rounded quotients reach each threshold.
At the first threshold all `n` denominators contribute, whereas the first floor term is `2 * n`.
This accounts for the correction `-n`.

For `n ≥ 1`, this count differs from `(π / 2 - 1) * n` by at most `7 * √n`,
and the proportion of odd rounded quotients tends to `π / 2 - 1`.
This proof uses the alternating floor-division estimate and a tail bound for Leibniz’s
series for `π / 4`, rather than the Gauss circle estimate.

## References

* Nicholas Dent and Caleb M. Shor, *On Residues of Rounded Shifted Fractions with a Common
  Numerator*, Journal of Integer Sequences **27** (2024), Article 24.2.5, pp. 1–39:
  Section 1 (pp. 1–2), Figure 1 (p. 2), Proposition 14 (p. 10), Proposition 21 (p. 14),
  and Proposition 32 (p. 20). https://cs.uwaterloo.ca/journals/JIS/VOL27/Shor/shor3.pdf
* The floor-sum comparison and limit argument follow the pattern of
  `ceilQuotientOddCount_asymptotic` in `MathlibExt/NumberTheory/FloorQuotientOddCount.lean`
  (https://github.com/facebookresearch/atlas-lean/pull/14444).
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

open Finset Filter Topology

-- At zero use `1` rather than `1/2` to incorporate the correction term of Proposition 14.
private noncomputable def roundedParityDenom (k : ℕ) : ℝ :=
  if k = 0 then 1 else ((2 * k + 1 : ℕ) : ℝ) / 2

private theorem round_odd_count_eq_sum_range (n : ℕ) :
    (roundQuotientOddCount n : ℝ) =
      ∑ k ∈ range (n + 1), (⌊(n : ℝ) / roundedParityDenom k⌋ : ℝ) * (-1) ^ k := by
  let f (k : ℕ) : ℝ := (⌊(n : ℝ) / roundedParityDenom k⌋ : ℝ) * (-1) ^ k
  let g (k : ℕ) : ℝ := ((2 * n / (2 * k + 1) : ℕ) : ℝ) * (-1) ^ k
  have hfg (k : ℕ) (hk : k ≠ 0) : f k = g k := by
    dsimp [f, g, roundedParityDenom]
    rw [ite_eq_right hk, div_div_eq_mul_div]
    have h : (n : ℝ) * 2 = ((2 * n : ℕ) : ℝ) := by push_cast; ring
    rw [h, Int.floor_div_natCast, Int.floor_natCast, ← Int.natCast_ediv, Int.cast_natCast]
  have hz : g n = 0 := by
    simp [g, Nat.div_eq_of_lt (show 2 * n < 2 * n + 1 by omega)]
  have hcount := congrArg (fun z : ℤ => (z : ℝ)) (roundQuotientOddCount_eq_alternating_sum n)
  push_cast at hcount
  rw [← Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range] at hcount
  have hcount' : (roundQuotientOddCount n : ℝ) = -(n : ℝ) + ∑ k ∈ range n, g k := by
    rw [hcount, show Order.succ n - 1 = n by rfl]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    have hindex : 2 * (1 + k) - 1 = 2 * k + 1 := by omega
    rw [hindex, ← Nat.cast_ofNat (R := ℤ) (n := 2), ← Nat.cast_mul, ← Int.natCast_ediv,
      Int.cast_natCast]
    simp [g, pow_add]
  change (roundQuotientOddCount n : ℝ) = ∑ k ∈ range (n + 1), f k
  have hs : (∑ k ∈ range (n + 1), g k) = ∑ k ∈ range n, g k := by
    rw [sum_range_succ, hz, add_zero]
  rw [hcount', ← hs, sum_range_succ' g, sum_range_succ' f]
  rw [sum_congr rfl (fun k _ => hfg (k + 1) (Nat.succ_ne_zero k))]
  simp [g, f, roundedParityDenom]
  ring

-- Pass the finite alternating-tail bound to the Leibniz series limit.
private theorem leibniz_partial_sum_error (m : ℕ) :
    |(∑ k ∈ range m, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) - Real.pi / 4| ≤
      1 / (2 * (m : ℝ) + 1) := by
  let f (k : ℕ) : ℝ := (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)
  rw [abs_sub_comm]
  refine le_of_tendsto (Real.tendsto_sum_pi_div_four.sub
    (tendsto_const_nhds (x := ∑ k ∈ range m, f k))).abs ?_
  filter_upwards [eventually_ge_atTop m] with N hN
  change |(∑ k ∈ range N, f k) - ∑ k ∈ range m, f k| ≤ 1 / (2 * (m : ℝ) + 1)
  rw [← sum_Ico_eq_sub f hN]
  have hanti : Antitone (fun k : ℕ => (2 * (k : ℝ) + 1)⁻¹) := by
    intro a b hab
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    exact inv_anti₀ (by positivity) (by linarith)
  simpa only [f, div_eq_mul_inv, one_mul] using
    AlternatingSumFloorDiv.abs_sum_Ico_neg_one_pow_mul_le hanti (fun _ => by positivity) m N

private theorem round_odd_count_error (n : ℕ) (hn : 1 ≤ n) :
    |(roundQuotientOddCount n : ℝ) - (Real.pi / 2 - 1) * n| ≤ 7 * Real.sqrt n := by
  have hb : Monotone roundedParityDenom := by
    intro a b hab
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    by_cases h : b = 0
    · have ha : a = 0 := by omega
      simp [roundedParityDenom, ha, h]
    · have hpos : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
      by_cases ha : a = 0 <;> simp [roundedParityDenom, ha, h] <;> linarith
  have hb₁ (k : ℕ) : 1 ≤ roundedParityDenom k := by
    simpa [roundedParityDenom] using hb (Nat.zero_le k)
  have hbk (k : ℕ) : (k : ℝ) ≤ roundedParityDenom k := by
    by_cases hk : k = 0
    · simp [roundedParityDenom, hk]
    · simp [roundedParityDenom, hk]
      linarith
  have hrange : ((range (n + 1)).filter fun k : ℕ => (k : ℝ) ≤ ↑n - 0) = range (n + 1) := by
    refine filter_true_of_mem fun k hk => ?_
    simpa only [sub_zero, Nat.cast_le] using Nat.le_of_lt_succ (mem_range.mp hk)
  have h := AlternatingSumFloorDiv.abs_sub_le_six_mul_sqrt (ν := 0) (by norm_num) (by norm_num)
    hb hb₁ hbk hn
  rw [hrange, sub_zero, ← round_odd_count_eq_sum_range] at h
  let s := ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k / roundedParityDenom k
  have hs : s = 2 * (∑ k ∈ range (n + 1), (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) - 1 := by
    dsimp only [s]
    rw [sum_range_succ', sum_range_succ', mul_add, mul_sum]
    have hterms : (∑ k ∈ range n, (-1 : ℝ) ^ (k + 1) / roundedParityDenom (k + 1)) =
        ∑ k ∈ range n, 2 * ((-1 : ℝ) ^ (k + 1) / (2 * (↑(k + 1) : ℝ) + 1)) := by
      refine sum_congr rfl fun k _ => ?_
      simp only [roundedParityDenom, Nat.succ_ne_zero, ite_false, Nat.cast_add, Nat.cast_mul,
        Nat.cast_one, Nat.cast_ofNat]
      rw [div_div_eq_mul_div, mul_comm ((-1 : ℝ) ^ (k + 1)), mul_div_assoc]
    rw [hterms]
    simp [roundedParityDenom]
    ring
  have htail : |(n : ℝ) * s - (Real.pi / 2 - 1) * n| ≤ 1 := by
    rw [hs, show (n : ℝ) * (2 * (∑ k ∈ range (n + 1), (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) - 1) -
      (Real.pi / 2 - 1) * n = (2 * (n : ℝ)) *
        ((∑ k ∈ range (n + 1), (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) - Real.pi / 4) by ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (n : ℝ))]
    calc
      _ ≤ (2 * (n : ℝ)) * (1 / (2 * (↑(n + 1 : ℕ) : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (leibniz_partial_sum_error (n + 1)) (by positivity)
      _ ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]
        push_cast
        linarith
  have hsqrt : 1 ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  calc
    _ = |((roundQuotientOddCount n : ℝ) - n * s) +
        (n * s - (Real.pi / 2 - 1) * n)| := by rw [sub_add_sub_cancel]
    _ ≤ |(roundQuotientOddCount n : ℝ) - n * s| + |n * s - (Real.pi / 2 - 1) * n| := abs_add_le _ _
    _ ≤ 6 * Real.sqrt n + 1 := add_le_add h htail
    _ ≤ _ := by linarith

/-- **Asymptotic density of odd rounded quotients.** There is a constant $C$ such that the
rounding sequence parity count $\mathcal{R}_n$ satisfies $|\mathcal{R}_n - (\pi/2 - 1)n| \le
C\sqrt{n}$ for every natural number $n \ge 1$; moreover $\mathcal{R}_n / n \to \pi/2 - 1$ as
$n \to \infty$.

Source: Nicholas Dent and Caleb M. Shor, *On Residues of Rounded Shifted
Fractions with a Common Numerator*, Journal of Integer Sequences 27 (2024),
Article 24.2.5, Proposition 21 (`jis-2024-24.2.5-prop-21`). -/
public theorem roundQuotientOddCount_asymptotic :
    (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      |(roundQuotientOddCount n : ℝ) - (Real.pi / 2 - 1) * n| ≤
        C * Real.sqrt n) ∧
    Tendsto (fun n : ℕ => (roundQuotientOddCount n : ℝ) / n) atTop
      (𝓝 (Real.pi / 2 - 1)) := by
  refine ⟨⟨7, round_odd_count_error⟩, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ => 7 / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop 7
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hspos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos_of_pos hnpos
  rw [Real.dist_eq, div_sub' hnpos.ne', abs_div, abs_of_pos hnpos,
    mul_comm (n : ℝ) (Real.pi / 2 - 1)]
  calc
    _ ≤ (7 * Real.sqrt n) / n := div_le_div_of_nonneg_right (round_odd_count_error n hn) hnpos.le
    _ = 7 / Real.sqrt n := by
      apply (div_eq_div_iff hnpos.ne' hspos.ne').2
      rw [mul_assoc, ← pow_two, Real.sq_sqrt hnpos.le]

end MetaMathlibExt
