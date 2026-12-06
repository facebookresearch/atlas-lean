/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.HigherANumbersBasePDigitPeriod
public import MathlibExt.NumberTheory.HigherANumbersDeltaDigitCriterion
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring


/-!
# Eventual periodicity of the rounding-indicator sums

The correction term `deltaZeroSumCorrection` and the eventual periodicity statement
`sum_higherANumberDelta_periodic` describe sums of the rounding indicator.

Source: Jeremy Booher, Jack Hsieh, Rakesh Rivera, Vincent Tran, James Upton, and Carol Wu,
*Higher a-Numbers in `ℤ_p`-Towers via Counting Lattice Points*, INTEGERS 26 (2026), Article A78,
Proposition 5.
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

private lemma correction_periodic (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1)
    {x : ℚ} (hx : 0 < x) (hxD : primeToPDen p x = tauDen p d)
    (e : ℕ) (he : basePDelay p x⁻¹ + 1 ≤ e) :
    deltaZeroSumCorrection p d x⁻¹ (e + basePPeriod p x⁻¹) =
      deltaZeroSumCorrection p d x⁻¹ e := by
  have hp : p.Prime := Fact.out
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero (Nat.sub_pos_of_lt hp.one_lt).ne' hd
  have htd : tauDen p d ∣ d := (towerTau_mul_integral_iff p d d).mp ⟨p + 1, by
    rw [towerTau, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hd0 : (d : ℚ) ≠ 0)]
    simp⟩
  have hcop : (tauDen p d).Coprime p := (hp.coprime_iff_not_dvd.mpr fun h => by
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (h.trans (htd.trans hd))
    have hp2 := hp.two_le
    omega).symm
  have hinv : primeToPNum p x⁻¹ = tauDen p d := by
    rw [primeToPNum, Rat.num_inv, Int.natAbs_mul,
      Int.natAbs_sign_of_ne_zero (Rat.num_pos.mpr hx).ne', one_mul, Int.natAbs_natCast]
    exact hxD
  have h := floor_mul_pow_modEq p (inv_pos.mpr hx)
  have h1 : ⌊x⁻¹ * (p : ℚ) ^ (e : ℤ)⌋ ≡
      ⌊x⁻¹ * (p : ℚ) ^ ((e : ℤ) + basePPeriod p x⁻¹)⌋ [ZMOD tauDen p d] := by
    simpa only [hinv] using h.1 e (by omega)
  have hm := (Int.modEq_and_modEq_iff_modEq_mul
    (by simpa only [Int.natAbs_natCast] using hcop)).mp ⟨h1, h.2 e he⟩
  have hnonneg (n : ℕ) : 0 ≤ x⁻¹ * (p : ℚ) ^ n :=
    mul_nonneg (inv_pos.mpr hx).le (pow_nonneg (Nat.cast_nonneg p) n)
  have hn : ⌊x⁻¹ * (p : ℚ) ^ e⌋₊ ≡
      ⌊x⁻¹ * (p : ℚ) ^ (e + basePPeriod p x⁻¹)⌋₊ [MOD tauDen p d * p] := by
    apply Int.natCast_modEq_iff.mp
    rw [Int.natCast_floor_eq_floor (hnonneg e),
      Int.natCast_floor_eq_floor (hnonneg (e + basePPeriod p x⁻¹))]
    rw [← Nat.cast_add] at hm
    simpa only [zpow_natCast, Nat.cast_mul] using hm
  unfold deltaZeroSumCorrection
  rw [hn.symm]

private lemma delta_sum_step (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1) (N : ℕ) :
    (∑ i ∈ Icc 1 N, (higherANumberDelta p d i : ℚ)) =
      (∑ i ∈ Icc 1 (N / p), (higherANumberDelta p d i : ℚ)) +
        ∑ i ∈ Icc 1 N, (higherANumberDeltaZero p d i : ℚ) := by
  have hp : p.Prime := Fact.out
  have hmul (i : ℕ) : higherANumberDelta p d (p * i) = higherANumberDelta p d i := by
    simpa only [pow_one] using (higherANumberDelta_periodicity p d hd).1 i 1
  have hsum : (∑ i ∈ Icc 1 (N / p), (higherANumberDelta p d i : ℚ)) =
      ∑ i ∈ (Icc 1 N).filter (p ∣ ·), (higherANumberDelta p d i : ℚ) := by
    apply sum_bij (fun i _ => p * i)
    · intro i hi
      have hi := mem_Icc.mp hi
      simp only [mem_filter, mem_Icc]
      refine ⟨⟨?_, ?_⟩, dvd_mul_right p i⟩
      · exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hp.ne_zero (by omega))
      · simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp hi.2
    · intro a ha b hb hab
      exact Nat.eq_of_mul_eq_mul_left hp.pos hab
    · intro b hb
      obtain ⟨hb, a, rfl⟩ := mem_filter.mp hb
      have hb := mem_Icc.mp hb
      have ha : a ∈ Icc 1 (N / p) := by
        simp only [mem_Icc]
        refine ⟨?_, (Nat.le_div_iff_mul_le hp.pos).mpr ?_⟩
        · by_contra h
          have : a = 0 := by omega
          simp [this] at hb
        · simpa only [Nat.mul_comm] using hb.2
      exact ⟨a, ha, rfl⟩
    · intro i hi
      simp only [hmul]
  calc
    _ = ∑ i ∈ Icc 1 N,
        ((if p ∣ i then (higherANumberDelta p d i : ℚ) else 0) +
          (higherANumberDeltaZero p d i : ℚ)) := by
      apply sum_congr rfl
      intro i hi
      by_cases h : p ∣ i
      · simp [h, higherANumberDeltaZero_eq_zero_of_dvd h]
      · simp [h, higherANumberDeltaZero_eq_of_not_dvd h]
    _ = _ := by rw [sum_add_distrib, ← sum_filter, ← hsum]

private lemma delta_zero_sum_eq (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1)
    (y : ℚ) (e : ℕ) :
    (∑ i ∈ Icc 1 ⌊y * (p : ℚ) ^ e⌋₊, (higherANumberDeltaZero p d i : ℚ)) =
      (⌊y * (p : ℚ) ^ e⌋₊ : ℚ) *
        (1 / 2 * (1 - 1 / (p : ℚ)) * (1 - 1 / (tauDen p d : ℚ))) +
      deltaZeroSumCorrection p d y e := by
  have hp : p.Prime := Fact.out
  have hL : 0 < tauDen p d * p := Nat.mul_pos (Rat.den_pos _) hp.pos
  have hper (i : ℕ) (hi : 1 ≤ i) :
      (higherANumberDeltaZero p d (i + tauDen p d * p) : ℚ) =
        (higherANumberDeltaZero p d i : ℚ) := by
    rw [← (higherANumberDelta_periodicity p d hd).2.1 i]
  have h := sum_Icc_of_periodic (fun i => (higherANumberDeltaZero p d i : ℚ)) hL hper
    ⌊y * (p : ℚ) ^ e⌋₊
  simp only [Nat.cast_mul] at h
  rw [higherANumberDeltaZero_average p d hd] at h
  exact h

private lemma sum_periodic_block (f : ℕ → ℚ) (D L : ℕ)
    (hf : ∀ i, D ≤ i → f (i + L) = f i) (n : ℕ) (hn : D ≤ n) :
    (∑ k ∈ range L, f (n + k)) = ∑ k ∈ range L, f (D + k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction m with
  | zero => simp
  | succ m ih =>
    have htel := sum_range_sub (fun k => f (D + m + k)) L
    have hshift : (∑ k ∈ range L, f (D + m + (k + 1))) =
        ∑ k ∈ range L, f (D + m + k) := by
      apply sub_eq_zero.mp
      rw [← sum_sub_distrib]
      simpa only [Nat.add_zero, hf (D + m) (by omega), sub_self] using htel
    calc
      _ = ∑ k ∈ range L, f (D + m + (k + 1)) := by
        apply sum_congr rfl
        intro k hk
        congr 1
        omega
      _ = _ := hshift.trans (ih (by omega))

private lemma sum_periodic_int_block (f : ℤ → ℚ) (D : ℤ) (L : ℕ)
    (hf : ∀ i, D ≤ i → f (i + L) = f i) (n : ℤ) (hn : D ≤ n) :
    (∑ k ∈ range L, f (n + k)) = ∑ k ∈ range L, f (D + k) := by
  have h := sum_periodic_block (fun k => f (D + k)) 0 L (by
    intro i hi
    simp only [Nat.cast_add]
    simpa only [add_assoc] using hf (D + i) (by omega)) (n - D).toNat (Nat.zero_le _)
  have he : D + ((n - D).toNat : ℤ) = n := by omega
  simpa only [Nat.cast_add, ← add_assoc, he, zero_add, Nat.cast_zero] using h

/-- **Eventual periodicity of the $\delta$ sums.** Let $p$ be a prime and $d$ a divisor of
$p - 1$; let $\delta$ be the rounding indicator, $\tau_D$ the denominator of $\tau = (p + 1)/d$
in lowest terms, and $F_y(e)$ the $\delta_0$ correction sum of Lemma 9. Let $x$ be a positive
rational such that the prime-to-$p$ part $x_D$ of the denominator of $x$ equals $\tau_D$, and
write $D = D_{x^{-1}}$, $L = L_{x^{-1}}$ and $\overline{x^{-1}}$ for the delay, the period and
the average repeating digit of the base-$p$ expansion of $x^{-1}$. Then
$F_{x^{-1}}(e + L) = F_{x^{-1}}(e)$ for every natural number $e \ge D + 1$. Moreover, with
$s = \max(D + 1, 0)$ and $\bar F = \frac{1}{L} \sum_{e=s}^{s+L-1} F_{x^{-1}}(e)$, there is a
function $B : \mathbb{N} \to \mathbb{Q}$ with $B(n + L) = B(n)$ for every natural number
$n \ge D$ such that for every natural number $n \ge D$,
$$\sum_{i=1}^{\lfloor p^n/x \rfloor} \delta(i) =
\frac{1}{2} x^{-1} \left(1 - \frac{1}{\tau_D}\right) p^n +
\left(\bar F - \frac{\overline{x^{-1}}}{2p} \left(1 - \frac{1}{\tau_D}\right)\right) n + B(n).$$

The paper's explicit $B$ (Equation (6)) is replaced by an existential.

Source: Jeremy Booher, Jack Hsieh, Rakesh Rivera, Vincent Tran, James Upton, and Carol Wu,
*Higher a-Numbers in `ℤ_p`-Towers via Counting Lattice Points*, INTEGERS 26 (2026), Article A78,
Proposition 5 (`integers-2026-A78-prop-5`). -/
public theorem sum_higherANumberDelta_periodic (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1)
    {x : ℚ} (hx : 0 < x) (hxD : primeToPDen p x = tauDen p d) :
    (∀ e : ℕ, basePDelay p x⁻¹ + 1 ≤ e →
        deltaZeroSumCorrection p d x⁻¹ (e + basePPeriod p x⁻¹) =
          deltaZeroSumCorrection p d x⁻¹ e) ∧
      ∃ B : ℕ → ℚ, (∀ n : ℕ, basePDelay p x⁻¹ ≤ n → B (n + basePPeriod p x⁻¹) = B n) ∧
        ∀ n : ℕ, basePDelay p x⁻¹ ≤ n →
          ∑ i ∈ Icc 1 ⌊(p : ℚ) ^ n / x⌋₊, (higherANumberDelta p d i : ℚ) =
            1 / 2 * x⁻¹ * (1 - 1 / (tauDen p d : ℚ)) * (p : ℚ) ^ n +
              ((∑ e ∈ Ico (basePDelay p x⁻¹ + 1).toNat
                    ((basePDelay p x⁻¹ + 1).toNat + basePPeriod p x⁻¹),
                    deltaZeroSumCorrection p d x⁻¹ e) / basePPeriod p x⁻¹ -
                basePDigitAverage p x⁻¹ / (2 * p) * (1 - 1 / (tauDen p d : ℚ))) * n +
              B n
    := by
  have hp : p.Prime := Fact.out
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  let y := x⁻¹
  let D := basePDelay p y
  let L := basePPeriod p y
  let F := deltaZeroSumCorrection p d y
  let q (n : ℕ) := y * (p : ℚ) ^ n
  let S (n : ℕ) := ∑ i ∈ Icc 1 ⌊q n⌋₊, (higherANumberDelta p d i : ℚ)
  let c : ℚ := 1 - 1 / (tauDen p d : ℚ)
  let a : ℚ := 1 / 2 * (1 - 1 / (p : ℚ)) * c
  let avg : ℚ := (∑ e ∈ Ico (D + 1).toNat ((D + 1).toNat + L), F e) / L
  let C : ℚ := avg - basePDigitAverage p y / (2 * p) * c
  let B (n : ℕ) := S n - 1 / 2 * y * c * (p : ℚ) ^ n - C * n
  have hF := correction_periodic p d hd hx hxD
  refine ⟨hF, B, ?_, ?_⟩
  · intro n hn
    change B (n + L) = B n
    by_cases hL : L = 0
    · simp only [hL, Nat.add_zero]
    have hLQ : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hL
    have hqnonneg (m : ℕ) : 0 ≤ q m :=
      mul_nonneg (inv_pos.mpr hx).le (pow_nonneg (Nat.cast_nonneg p) m)
    have hfloor (m : ℕ) : (⌊q m⌋₊ : ℚ) = q m - Int.fract (q m) := by
      rw [natCast_floor_eq_intCast_floor (hqnonneg m)]
      simp only [Int.fract, sub_sub_cancel]
    have hdiv (m : ℕ) : ⌊q (m + 1)⌋₊ / p = ⌊q m⌋₊ := by
      rw [← Nat.floor_div_natCast]
      congr 1
      simp only [q, pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hpQ]
    have hstep (m : ℕ) : S (m + 1) = S m + (⌊q (m + 1)⌋₊ : ℚ) * a + F (m + 1) := by
      dsimp only [S]
      rw [delta_sum_step p d hd, hdiv, delta_zero_sum_eq p d hd y (m + 1)]
      simp only [q, a, c, F, add_assoc]
    have hBstep (m : ℕ) :
        B (m + 1) - B m = F (m + 1) - a * Int.fract (q (m + 1)) - C := by
      dsimp only [B]
      rw [hstep, hfloor]
      dsimp only [q, a, c]
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    have hsumF : (∑ k ∈ range L, F (n + 1 + k)) =
        ∑ e ∈ Ico (D + 1).toNat ((D + 1).toNat + L), F e := by
      rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      apply sum_periodic_block
      · intro i hi
        exact hF i (by dsimp only [D, y] at hi ⊢; omega)
      · dsimp only [D, y] at hn ⊢
        omega
    let f (m : ℤ) := Int.fract (y * (p : ℚ) ^ m)
    have hf := fract_mul_pow_periodic p (inv_pos.mpr hx)
    have hsumfr : (∑ k ∈ range L, Int.fract (q (n + 1 + k))) =
        basePDigitAverage p y / ((p : ℚ) - 1) * L := by
      have h := sum_periodic_int_block f D L hf.1 (n + 1) (by
        dsimp only [D, y] at hn ⊢
        omega)
      have havg : (∑ k ∈ range L, f (D + k)) / L =
          basePDigitAverage p y / ((p : ℚ) - 1) := by
        simpa [Int.Ico_eq_finset_map, sum_map, f, D, L] using hf.2
      rw [(div_eq_iff hLQ).mp havg] at h
      simpa only [f, q, Nat.cast_add, zpow_add₀ hpQ, zpow_natCast, pow_add,
        Nat.cast_one, zpow_one, pow_one] using h
    have htel := sum_range_sub (fun k => B (n + k)) L
    have hzero : (∑ k ∈ range L, (B (n + (k + 1)) - B (n + k))) = 0 := by
      have hbs (k : ℕ) : B (n + (k + 1)) - B (n + k) =
          F (n + 1 + k) - a * Int.fract (q (n + 1 + k)) - C := by
        simpa only [add_assoc, add_comm 1 k] using hBstep (n + k)
      simp_rw [hbs]
      rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, hsumF, hsumfr]
      simp only [sum_const, card_range, nsmul_eq_mul]
      dsimp only [C, avg, a]
      field_simp [hLQ, hpQ, sub_ne_zero.mpr hp1.ne']
      ring
    apply sub_eq_zero.mp
    simpa only [Nat.add_zero] using htel.symm.trans hzero
  · intro n hn
    rw [div_eq_mul_inv, mul_comm ((p : ℚ) ^ n) x⁻¹]
    change S n = 1 / 2 * y * c * (p : ℚ) ^ n + C * n + B n
    dsimp only [B]
    ring

end

end MetaMathlibExt
