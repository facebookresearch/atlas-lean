/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.NumberTheory.CeilQuotientOddCount
import Mathlib.Algebra.Ring.GeomSum
import MathlibExt.Analysis.SpecialFunctions.Log.AlternatingHarmonic
import MathlibExt.NumberTheory.AlternatingSumFloorDiv
import MathlibExt.NumberTheory.FloorDivisionCounts

/-!
# The floor parity sum and the ceiling parity asymptotics

At each denominator the alternating sum over the thresholds reached by its quotient
is the oddness indicator. Summing by threshold instead counts the denominators for
which the quotient is at least that threshold.

For `n ≥ 1`, the number of odd ceiling quotients differs from `(1 - log 2) * n`
by at most a constant times `√n`, and its ratio to `n` tends to `1 - log 2`.
The proof complements the odd floor count at `n - 1`. For that count, the alternating
floor-division estimate and the alternating harmonic remainder give the error bound.

## References

* Nicholas Dent and Caleb M. Shor, *On Residues of Rounded Shifted Fractions with a Common
  Numerator*, Journal of Integer Sequences **27** (2024), Article 24.2.5, pp. 1–39:
  Proposition 2 (p. 6), Propositions 7 and 9 (p. 8), Corollary 10 (p. 9), and the
  alternating floor-division estimate of Proposition 32 (p. 20).
  https://cs.uwaterloo.ca/journals/JIS/VOL27/Shor/shor3.pdf
-/

namespace MetaMathlibExt

open Filter Finset Topology

private theorem sum_floor_thresholds {q n : ℕ} (hq : q ≤ n) :
    (∑ d ∈ Icc 1 n, if d ≤ q then (-1 : ℤ) ^ (d + 1) else 0) =
      if Odd q then 1 else 0 := by
  have hfilter : (Icc 1 n).filter (· ≤ q) = Icc 1 q := by
    ext d
    simp only [mem_filter, mem_Icc]
    omega
  rw [← sum_filter, hfilter, ← Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range]
  simp [Nat.add_comm 1, pow_succ, ← Nat.not_even_iff_odd]

/-- **The floor parity count as an alternating sum.** Let $\mathcal{F}_n$ be the number of
integers $k$ with $1 \le k \le n$ for which $\lfloor n/k \rfloor$ is odd. For every natural
number $n$, $\mathcal{F}_n = \sum_{d=1}^{n} \lfloor n/d \rfloor (-1)^{d+1}$.

Source: Nicholas Dent and Caleb M. Shor, *On Residues of Rounded Shifted
Fractions with a Common Numerator*, Journal of Integer Sequences 27 (2024),
Article 24.2.5, Proposition 2 (`jis-2024-24.2.5-prop-2`). -/
public theorem floorQuotientOddCount_eq_alternating_sum (n : ℕ) :
    (floorQuotientOddCount n : ℤ) =
      ∑ d ∈ Finset.Icc 1 n, ((n / d : ℕ) : ℤ) * (-1) ^ (d + 1) := by
  calc
    (floorQuotientOddCount n : ℤ) = ∑ k ∈ Icc 1 n, (if Odd (n / k) then 1 else 0) := by
      simp only [floorQuotientOddCount, sum_boole]
    _ = ∑ d ∈ Icc 1 n, ∑ k ∈ Icc 1 n, if d ≤ n / k then (-1 : ℤ) ^ (d + 1) else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun k _ => (sum_floor_thresholds (Nat.div_le_self n k)).symm
    _ = _ := by
      refine sum_congr rfl fun d hd => ?_
      rw [← sum_filter, sum_const, floor_div_sequence_card_ge n d (mem_Icc.mp hd).1]
      simp

-- Reindex the floor formula from 1, keeping the extra zero term at `k = n`.
private theorem floor_odd_count_eq_sum_range (n : ℕ) :
    (floorQuotientOddCount n : ℝ) =
      ∑ k ∈ range (n + 1), (⌊(n : ℝ) / ((k : ℝ) + 1)⌋ : ℝ) * (-1) ^ k := by
  have h := congrArg (fun z : ℤ => (z : ℝ)) (floorQuotientOddCount_eq_alternating_sum n)
  push_cast at h
  rw [← Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range] at h
  have hfloor (k : ℕ) : (⌊(n : ℝ) / ((k : ℝ) + 1)⌋ : ℝ) = (n / (k + 1) : ℕ) := by
    rw [← Nat.cast_succ, Int.floor_div_natCast, Int.floor_natCast, ← Int.natCast_ediv,
      Int.cast_natCast]
  rw [sum_range_succ, hfloor, Nat.div_eq_of_lt (Nat.lt_succ_self n), Nat.cast_zero, zero_mul,
    add_zero, h, show Order.succ n - 1 = n by rfl]
  refine sum_congr rfl fun k _ => ?_
  rw [hfloor, add_comm 1 k, ← Int.natCast_ediv, Int.cast_natCast]
  simp [pow_add]

-- Pass the finite alternating-tail estimate to the limit.
private theorem alternating_harmonic_remainder (m : ℕ) :
    |(∑ k ∈ range m, (-1 : ℝ) ^ k / ((k : ℝ) + 1)) - Real.log 2| ≤ 1 / ((m : ℝ) + 1) := by
  let f (k : ℕ) : ℝ := (-1 : ℝ) ^ k / ((k : ℝ) + 1)
  have hlim := (Real.tendsto_sum_alternating_harmonic.sub
    (tendsto_const_nhds (x := ∑ k ∈ range m, f k))).abs
  rw [abs_sub_comm]
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop m] with N hN
  change |(∑ k ∈ range N, f k) - ∑ k ∈ range m, f k| ≤ 1 / ((m : ℝ) + 1)
  rw [← sum_Ico_eq_sub f hN]
  have hanti : Antitone (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) := by
    intro a b hab
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (add_le_add (Nat.cast_le.mpr hab) le_rfl)
  simpa only [f, div_eq_mul_inv, one_mul] using
    AlternatingSumFloorDiv.abs_sum_Ico_neg_one_pow_mul_le hanti (fun _ => by positivity) m N

private theorem floor_odd_count_error (n : ℕ) :
    |(floorQuotientOddCount n : ℝ) - n * Real.log 2| ≤ 6 * Real.sqrt n + 1 := by
  obtain rfl | hn := n.eq_zero_or_pos
  · rw [floor_odd_count_eq_sum_range]
    norm_num
  have hrange : ((range (n + 1)).filter fun k : ℕ => (k : ℝ) ≤ ↑n - 0) = range (n + 1) := by
    apply filter_true_of_mem
    intro k hk
    rw [sub_zero, Nat.cast_le]
    exact Nat.le_of_lt_succ (mem_range.mp hk)
  have hb : Monotone (fun k : ℕ => (k : ℝ) + 1) := fun _ _ h =>
    add_le_add (Nat.cast_le.mpr h) le_rfl
  have h := AlternatingSumFloorDiv.abs_sub_le_six_mul_sqrt (ν := 0) (by norm_num) (by norm_num)
    hb (fun k => by linarith [Nat.cast_nonneg (α := ℝ) k])
    (fun _ => by simp) (n := n) hn
  rw [hrange, sub_zero, ← floor_odd_count_eq_sum_range] at h
  let s : ℝ := ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k / ((k : ℝ) + 1)
  change |(floorQuotientOddCount n : ℝ) - n * s| ≤ 6 * Real.sqrt n at h
  have htail : |(n : ℝ) * s - n * Real.log 2| ≤ 1 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    calc
      _ ≤ (n : ℝ) * (1 / ((↑(n + 1 : ℕ) : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (alternating_harmonic_remainder (n + 1)) (Nat.cast_nonneg n)
      _ ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]
        push_cast
        linarith
  rw [show (floorQuotientOddCount n : ℝ) - n * Real.log 2 =
    ((floorQuotientOddCount n : ℝ) - n * s) + (n * s - n * Real.log 2) by ring]
  exact (abs_add_le _ _).trans (add_le_add h htail)

/-- **Asymptotics of the ceiling parity count.** Let $\mathcal{C}_n$ be the number of integers
$k$ with $1 \le k \le n$ for which $\lceil n/k \rceil$ is odd. There is a real constant $C$ such
that $|\mathcal{C}_n - (1 - \log 2)\, n| \le C \sqrt{n}$ for every integer $n \ge 1$, and
$\mathcal{C}_n / n \to 1 - \log 2$ as $n \to \infty$.

Source: Nicholas Dent and Caleb M. Shor, *On Residues of Rounded Shifted
Fractions with a Common Numerator*, Journal of Integer Sequences 27 (2024),
Article 24.2.5, Corollary 10 (`jis-2024-24.2.5-cor-10`). -/
public theorem ceilQuotientOddCount_asymptotic :
    (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      |(ceilQuotientOddCount n : ℝ) - (1 - Real.log 2) * n| ≤
        C * Real.sqrt n) ∧
    Tendsto (fun n : ℕ => (ceilQuotientOddCount n : ℝ) / n) atTop
      (𝓝 (1 - Real.log 2)) := by
  have herr (n : ℕ) (hn : 1 ≤ n) :
      |(ceilQuotientOddCount n : ℝ) - (1 - Real.log 2) * n| ≤ 8 * Real.sqrt n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hc : (ceilQuotientOddCount (k + 1) : ℝ) = (k : ℝ) + 1 - floorQuotientOddCount k := by
      exact_mod_cast ceilQuotientOddCount_succ_eq k
    have hlog : |Real.log 2| ≤ 1 := by
      rw [abs_of_nonneg (Real.log_nonneg (by norm_num))]
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      norm_num at h
      exact h
    have hsqrt : Real.sqrt (k : ℝ) ≤ Real.sqrt (↑(k + 1 : ℕ)) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
    have hone : 1 ≤ Real.sqrt (↑(k + 1 : ℕ)) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
    rw [hc, Nat.cast_succ, show (k : ℝ) + 1 - floorQuotientOddCount k -
      (1 - Real.log 2) * ((k : ℝ) + 1) =
        (k * Real.log 2 - floorQuotientOddCount k) + Real.log 2 by ring]
    calc
      _ ≤ |(k : ℝ) * Real.log 2 - floorQuotientOddCount k| + |Real.log 2| := abs_add_le _ _
      _ ≤ (6 * Real.sqrt k + 1) + 1 := by
        rw [abs_sub_comm ((k : ℝ) * Real.log 2)]
        exact add_le_add (floor_odd_count_error k) hlog
      _ ≤ _ := by
        push_cast at hsqrt hone
        linarith
  refine ⟨⟨8, herr⟩, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ => 8 / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop 8
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hspos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos_of_pos hnpos
  rw [Real.dist_eq, div_sub' hnpos.ne', abs_div, abs_of_pos hnpos,
    mul_comm (n : ℝ) (1 - Real.log 2)]
  calc
    _ ≤ (8 * Real.sqrt n) / n := div_le_div_of_nonneg_right (herr n hn) hnpos.le
    _ = 8 / Real.sqrt n := by
      apply (div_eq_div_iff hnpos.ne' hspos.ne').2
      rw [mul_assoc, ← pow_two, Real.sq_sqrt hnpos.le]

end MetaMathlibExt
