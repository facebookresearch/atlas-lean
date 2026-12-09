/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.HigherANumbersDeltaDigitCriterion
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.HigherANumbersPeriodicSum

/-!
# Sum of `δ` up to `⌊p^n/x⌋`

For a prime `p`, a natural number `d` dividing `p - 1`, a rational number `x ≥ 1` and a
natural number `n`, the sum of the rounding indicator `δ` over `1 ≤ i ≤ ⌊p^n/x⌋` is
expressed through the average of its variant `δ₀` over one period and the correction
sums `F` (`MetaMathlibExt.deltaZeroSumCorrection`). Peeling off one `p`-adic layer at a
time splits the sum into the `δ₀` sums below each cutoff `⌊p^e/x⌋`; each is evaluated by
periodicity (`MetaMathlibExt.sum_Icc_of_periodic`) and the average value
(`MetaMathlibExt.higherANumberDeltaZero_average`), and the main term comes from the
geometric sum of the cutoffs.

## References

* Jeremy Booher, Jack Hsieh, Rakesh Rivera, Vincent Tran, James Upton, and Carol Wu,
  *Higher a-Numbers in `ℤ_p`-Towers via Counting Lattice Points*, INTEGERS 26 (2026),
  Article A78, Corollary 4.
-/

open Finset

namespace MetaMathlibExt

@[expose] public section

/-- **The correction term $F_y$ for sums of $\delta_0$.** For natural numbers $p$, $d$ and $e$
and a rational number $y$, let $\delta_0$ be the variant of the rounding indicator for $p$ and
$d$, let $\tau_D$ be the denominator in lowest terms of $\tau = (p + 1)/d$ (with $\tau = 0$ when
$d = 0$), and let $m = \lfloor y p^e \rfloor \bmod \tau_D p$, where $\lfloor y p^e \rfloor$ is
read as $0$ when $y p^e < 0$. Define
$$F_y(e) = \sum_{k=1}^{m} \left(\delta_0(k) - \frac12 \left(1 - \frac1p\right)
\left(1 - \frac1{\tau_D}\right)\right),$$
with the conventions that $1/0 = 0$ and that reduction modulo $0$ is the identity (both matter
only when $p = 0$).

In Lemma 9 this is used with $y = x^{-1}$, written $F_{x^{-1}}$.

Source: Booher, Hsieh, Rivera, Tran, Upton, and Wu, *Higher a-Numbers in `ℤ_p`-Towers via
Counting Lattice Points*, INTEGERS 26 (2026), Article A78,
Lemma 9 (`F_{x^{-1}}`). -/
noncomputable def deltaZeroSumCorrection (p d : ℕ) (y : ℚ) (e : ℕ) : ℚ :=
  ∑ k ∈ Icc 1 (⌊y * (p : ℚ) ^ e⌋₊ % (tauDen p d * p)),
    ((higherANumberDeltaZero p d k : ℚ) - 1 / 2 * (1 - 1 / (p : ℚ)) * (1 - 1 / (tauDen p d : ℚ)))

/- Multiples of `p` below one cutoff index the previous cutoff. -/
private theorem mul_mem_Icc_floor_iff (p : ℕ) [Fact p.Prime] {x : ℚ} (hx : 1 ≤ x)
    (n j : ℕ) :
    p * j ≤ ⌊(p : ℚ) ^ (n + 1) / x⌋₊ ↔ j ≤ ⌊(p : ℚ) ^ n / x⌋₊ := by
  have hp : p.Prime := Fact.out
  have hp0 : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hx0 : (0 : ℚ) < x := zero_lt_one.trans_le hx
  have hq1 : (0 : ℚ) ≤ (p : ℚ) ^ (n + 1) / x :=
    div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hx0.le
  have hq2 : (0 : ℚ) ≤ (p : ℚ) ^ n / x :=
    div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hx0.le
  have heq : (p : ℚ) ^ (n + 1) / x = (p : ℚ) * ((p : ℚ) ^ n / x) := by
    rw [pow_succ']; ring
  rw [Nat.le_floor_iff hq1, Nat.le_floor_iff hq2, Nat.cast_mul, heq]
  constructor
  · intro h; exact le_of_mul_le_mul_left h hp0
  · intro h; exact mul_le_mul_of_nonneg_left h hp0.le

/- The multiples of `p` in one cutoff are the previous cutoff scaled by `p`. -/
private theorem filter_dvd_eq_image (p : ℕ) [Fact p.Prime] {x : ℚ} (hx : 1 ≤ x)
    (n : ℕ) :
    (Icc 1 ⌊(p : ℚ) ^ (n + 1) / x⌋₊).filter (fun i => p ∣ i) =
      (Icc 1 ⌊(p : ℚ) ^ n / x⌋₊).image (fun j => p * j) := by
  ext i
  simp only [mem_filter, mem_image, mem_Icc]
  constructor
  · rintro ⟨⟨hi1, hi2⟩, hdiv⟩
    obtain ⟨j, rfl⟩ := hdiv
    refine ⟨j, ⟨?_, (mul_mem_Icc_floor_iff p hx n j).mp hi2⟩, rfl⟩
    rcases j with _ | j
    · simp at hi1
    · exact Nat.succ_pos j
  · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
    exact ⟨⟨Nat.mul_pos (Fact.out : p.Prime).pos hj1,
      (mul_mem_Icc_floor_iff p hx n j).mpr hj2⟩, dvd_mul_right p j⟩

/- Summing `δ` over multiples of `p` drops one factor of `p` from the cutoff. -/
private theorem sum_filter_dvd_eq (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1)
    {x : ℚ} (hx : 1 ≤ x) (n : ℕ) :
    ∑ i ∈ (Icc 1 ⌊(p : ℚ) ^ (n + 1) / x⌋₊).filter (fun i => p ∣ i),
        (higherANumberDelta p d i : ℚ) =
      ∑ i ∈ Icc 1 ⌊(p : ℚ) ^ n / x⌋₊, (higherANumberDelta p d i : ℚ) := by
  have hInj : Set.InjOn (fun j => p * j) ↑(Icc 1 ⌊(p : ℚ) ^ n / x⌋₊) := by
    intro a _ b _ hab
    exact mul_left_cancel₀ (Fact.out : p.Prime).ne_zero hab
  rw [filter_dvd_eq_image p hx n, sum_image hInj]
  refine sum_congr rfl fun j _ => ?_
  have h := (higherANumberDelta_periodicity p d hd).1 j 1
  rw [pow_one] at h
  exact_mod_cast h

/- The non-multiples contribute the `δ₀` sum. -/
private theorem sum_filter_not_dvd_eq (p d : ℕ) {x : ℚ} (n : ℕ) :
    ∑ i ∈ (Icc 1 ⌊(p : ℚ) ^ (n + 1) / x⌋₊).filter (fun i => ¬ p ∣ i),
        (higherANumberDelta p d i : ℚ) =
      ∑ i ∈ Icc 1 ⌊(p : ℚ) ^ (n + 1) / x⌋₊,
        (higherANumberDeltaZero p d i : ℚ) := by
  rw [Finset.sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : p ∣ i <;> simp [h, higherANumberDeltaZero]

/- Peeling off the top `p`-adic layer. -/
private theorem sum_layer_eq (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1)
    {x : ℚ} (hx : 1 ≤ x) (n : ℕ) :
    ∑ i ∈ Icc 1 ⌊(p : ℚ) ^ (n + 1) / x⌋₊, (higherANumberDelta p d i : ℚ) =
      (∑ i ∈ Icc 1 ⌊(p : ℚ) ^ n / x⌋₊, (higherANumberDelta p d i : ℚ)) +
        ∑ i ∈ Icc 1 ⌊(p : ℚ) ^ (n + 1) / x⌋₊,
          (higherANumberDeltaZero p d i : ℚ) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Icc 1 ⌊(p : ℚ) ^ (n + 1) / x⌋₊) (fun i => p ∣ i)
    (fun i => (higherANumberDelta p d i : ℚ))
  have hmul := sum_filter_dvd_eq p d hd hx n
  have hzero := sum_filter_not_dvd_eq p d (x := x) n
  calc ∑ i ∈ Icc 1 ⌊(p : ℚ) ^ (n + 1) / x⌋₊, (higherANumberDelta p d i : ℚ)
      = (∑ i ∈ (Icc 1 ⌊(p : ℚ) ^ (n + 1) / x⌋₊).filter (fun i => p ∣ i),
          (higherANumberDelta p d i : ℚ)) +
        ∑ i ∈ (Icc 1 ⌊(p : ℚ) ^ (n + 1) / x⌋₊).filter (fun i => ¬ p ∣ i),
          (higherANumberDelta p d i : ℚ) := hsplit.symm
    _ = _ := by rw [hmul, hzero]

/- Splitting the `δ` sum by `p`-adic valuation. -/
private theorem sum_delta_eq_sum_deltaZero (p d : ℕ) [Fact p.Prime]
    (hd : d ∣ p - 1) {x : ℚ} (hx : 1 ≤ x) (n : ℕ) :
    ∑ i ∈ Icc 1 ⌊(p : ℚ) ^ n / x⌋₊, (higherANumberDelta p d i : ℚ) =
      ∑ e ∈ range (n + 1),
        ∑ i ∈ Icc 1 ⌊(p : ℚ) ^ e / x⌋₊, (higherANumberDeltaZero p d i : ℚ) := by
  induction n with
  | zero =>
    have h10 : (0 : ℕ) + 1 = 1 := rfl
    rw [h10, Finset.sum_range_one]
    refine sum_congr rfl fun i hi => ?_
    have hp : p.Prime := Fact.out
    have hx0 : (0 : ℚ) < x := zero_lt_one.trans_le hx
    have hi1 : i = 1 := by
      have h2 : (i : ℚ) ≤ 1 := by
        have h3 : (i : ℚ) ≤ (p : ℚ) ^ 0 / x :=
          (Nat.le_floor_iff (div_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
            hx0.le)).mp (mem_Icc.mp hi).2
        rw [pow_zero] at h3
        exact h3.trans (div_le_one hx0 |>.mpr hx)
      have h4 : i ≤ 1 := by exact_mod_cast h2
      exact le_antisymm h4 (mem_Icc.mp hi).1
    rw [hi1]
    have hndiv : ¬ p ∣ 1 := fun h => hp.ne_one (Nat.dvd_one.mp h)
    exact_mod_cast (higherANumberDeltaZero_eq_of_not_dvd hndiv).symm
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact sum_layer_eq p d hd hx n

/- Evaluating a `δ₀` sum by periodicity. -/
private theorem sum_deltaZero_eq (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1)
    (N : ℕ) :
    ∑ i ∈ Icc 1 N, (higherANumberDeltaZero p d i : ℚ) =
      (N : ℚ) * (1 / 2 * (1 - 1 / (p : ℚ)) * (1 - 1 / (tauDen p d : ℚ))) +
        ∑ k ∈ Icc 1 (N % (tauDen p d * p)),
          ((higherANumberDeltaZero p d k : ℚ) -
            1 / 2 * (1 - 1 / (p : ℚ)) * (1 - 1 / (tauDen p d : ℚ))) := by
  have hp : p.Prime := Fact.out
  have hD : 0 < tauDen p d := Rat.den_pos _
  have hL : 0 < tauDen p d * p := Nat.mul_pos hD hp.pos
  have hf : ∀ i, 1 ≤ i →
      (higherANumberDeltaZero p d (i + tauDen p d * p) : ℚ) =
        (higherANumberDeltaZero p d i : ℚ) := by
    intro i _
    exact_mod_cast ((higherANumberDelta_periodicity p d hd).2.1 i).symm
  have h := sum_Icc_of_periodic (fun i => (higherANumberDeltaZero p d i : ℚ))
    hL hf N
  have havg := higherANumberDeltaZero_average p d hd
  simpa only [Nat.cast_mul, havg] using h

/-- **Sum of $\delta$ up to $\lfloor p^n/x \rfloor$.** Let $p$ be a prime and $d$ a divisor of
$p - 1$; let $\delta$ be the rounding indicator, $\tau_D$ the denominator of $\tau = (p + 1)/d$
in lowest terms, and $F_y(e)$ the $\delta_0$ correction sum of Lemma 9. For every rational
$x \ge 1$ and every natural number $n$,
$$\sum_{i=1}^{\lfloor p^n/x \rfloor} \delta(i) =
\frac{1}{2} \left(1 - \frac{1}{\tau_D}\right) \left(p^n - \frac{1}{p}\right) x^{-1} -
\frac{1}{2} \left(1 - \frac{1}{p}\right) \left(1 - \frac{1}{\tau_D}\right)
\sum_{e=0}^{n} \left(x^{-1} p^e - \lfloor x^{-1} p^e \rfloor\right) +
\sum_{e=0}^{n} F_{x^{-1}}(e).$$

The paper's positivity of $n$ is dropped (the identity holds at $n = 0$).

Source: Jeremy Booher, Jack Hsieh, Rakesh Rivera, Vincent Tran, James Upton, and Carol Wu,
*Higher a-Numbers in `ℤ_p`-Towers via Counting Lattice Points*, INTEGERS 26 (2026), Article A78,
Corollary 4 (`integers-2026-A78-cor-4`). -/
public theorem sum_higherANumberDelta_eq (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1)
    {x : ℚ} (hx : 1 ≤ x) (n : ℕ) :
    ∑ i ∈ Icc 1 ⌊(p : ℚ) ^ n / x⌋₊, (higherANumberDelta p d i : ℚ) =
      1 / 2 * (1 - 1 / (tauDen p d : ℚ)) * ((p : ℚ) ^ n - 1 / p) * x⁻¹ -
        1 / 2 * (1 - 1 / (p : ℚ)) * (1 - 1 / (tauDen p d : ℚ)) *
          ∑ e ∈ range (n + 1), Int.fract (x⁻¹ * (p : ℚ) ^ e) +
        ∑ e ∈ range (n + 1), deltaZeroSumCorrection p d x⁻¹ e := by
  have hp : p.Prime := Fact.out
  have hx0 : (0 : ℚ) < x := zero_lt_one.trans_le hx
  rw [sum_delta_eq_sum_deltaZero p d hd hx n]
  have hper : ∀ e ∈ range (n + 1),
      (∑ i ∈ Icc 1 ⌊(p : ℚ) ^ e / x⌋₊, (higherANumberDeltaZero p d i : ℚ)) =
        (⌊x⁻¹ * (p : ℚ) ^ e⌋₊ : ℚ) *
            (1 / 2 * (1 - 1 / (p : ℚ)) * (1 - 1 / (tauDen p d : ℚ))) +
          deltaZeroSumCorrection p d x⁻¹ e := by
    intro e _
    have hfloor : ⌊(p : ℚ) ^ e / x⌋₊ = ⌊x⁻¹ * (p : ℚ) ^ e⌋₊ := by
      congr 1
      rw [div_eq_mul_inv, mul_comm]
    rw [hfloor]
    have h := sum_deltaZero_eq p d hd ⌊x⁻¹ * (p : ℚ) ^ e⌋₊
    rw [h]
    simp only [deltaZeroSumCorrection]
  have hsum := Finset.sum_congr rfl hper
  rw [hsum, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hN : ∀ e ∈ range (n + 1),
      (⌊x⁻¹ * (p : ℚ) ^ e⌋₊ : ℚ) = x⁻¹ * (p : ℚ) ^ e - Int.fract (x⁻¹ * (p : ℚ) ^ e) := by
    intro e _
    have hnn : (0 : ℚ) ≤ x⁻¹ * (p : ℚ) ^ e :=
      mul_nonneg (inv_nonneg.mpr hx0.le) (pow_nonneg (Nat.cast_nonneg _) _)
    have h1 : (⌊x⁻¹ * (p : ℚ) ^ e⌋₊ : ℤ) = ⌊x⁻¹ * (p : ℚ) ^ e⌋ :=
      Int.natCast_floor_eq_floor hnn
    have h1q : (⌊x⁻¹ * (p : ℚ) ^ e⌋₊ : ℚ) = (⌊x⁻¹ * (p : ℚ) ^ e⌋ : ℚ) := by
      exact_mod_cast h1
    have h2 := Int.floor_add_fract (x⁻¹ * (p : ℚ) ^ e)
    linarith
  have hsumN : (∑ e ∈ range (n + 1), (⌊x⁻¹ * (p : ℚ) ^ e⌋₊ : ℚ)) =
      x⁻¹ * (∑ e ∈ range (n + 1), (p : ℚ) ^ e) -
        ∑ e ∈ range (n + 1), Int.fract (x⁻¹ * (p : ℚ) ^ e) := by
    have h1 : (∑ e ∈ range (n + 1), (⌊x⁻¹ * (p : ℚ) ^ e⌋₊ : ℚ)) =
        ∑ e ∈ range (n + 1), (x⁻¹ * (p : ℚ) ^ e - Int.fract (x⁻¹ * (p : ℚ) ^ e)) :=
      Finset.sum_congr rfl hN
    rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsumN]
  have hG : (1 - 1 / (p : ℚ)) * (∑ e ∈ range (n + 1), (p : ℚ) ^ e) =
      (p : ℚ) ^ n - 1 / (p : ℚ) := by
    have hgeom := geom_sum_mul (p : ℚ) (n + 1)
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have h1 : (p : ℚ) * ((1 - 1 / (p : ℚ)) * (∑ e ∈ range (n + 1), (p : ℚ) ^ e)) =
        (p : ℚ) ^ (n + 1) - 1 := by
      have h2 : (p : ℚ) * (1 - 1 / (p : ℚ)) = (p : ℚ) - 1 := by
        rw [mul_sub, mul_one, mul_one_div_cancel hp0]
      calc (p : ℚ) * ((1 - 1 / (p : ℚ)) * (∑ e ∈ range (n + 1), (p : ℚ) ^ e))
          = ((p : ℚ) * (1 - 1 / (p : ℚ))) * (∑ e ∈ range (n + 1), (p : ℚ) ^ e) :=
            (mul_assoc _ _ _).symm
        _ = ((p : ℚ) - 1) * (∑ e ∈ range (n + 1), (p : ℚ) ^ e) := by rw [h2]
        _ = (p : ℚ) ^ (n + 1) - 1 := by
            rw [mul_comm ((p : ℚ) - 1) _]; exact hgeom
    have h3 : (p : ℚ) * ((p : ℚ) ^ n - 1 / (p : ℚ)) = (p : ℚ) ^ (n + 1) - 1 := by
      rw [mul_sub, ← pow_succ', mul_one_div_cancel hp0]
    exact mul_left_cancel₀ hp0 (h1.trans h3.symm)
  have key : (x⁻¹ * (∑ e ∈ range (n + 1), (p : ℚ) ^ e)) *
        (1 / 2 * (1 - 1 / (p : ℚ)) * (1 - 1 / (tauDen p d : ℚ))) =
      1 / 2 * (1 - 1 / (tauDen p d : ℚ)) * ((p : ℚ) ^ n - 1 / p) * x⁻¹ := by
    have h2 : (x⁻¹ * (∑ e ∈ range (n + 1), (p : ℚ) ^ e)) *
          (1 / 2 * (1 - 1 / (p : ℚ)) * (1 - 1 / (tauDen p d : ℚ))) =
        ((1 / 2 * (1 - 1 / (tauDen p d : ℚ))) * x⁻¹) *
          ((1 - 1 / (p : ℚ)) * (∑ e ∈ range (n + 1), (p : ℚ) ^ e)) := by
      ring
    rw [h2, hG]
    ring
  rw [sub_mul, key]
  ring

end

end MetaMathlibExt
