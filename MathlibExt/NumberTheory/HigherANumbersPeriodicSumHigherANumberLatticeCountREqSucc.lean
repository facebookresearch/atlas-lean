/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.HigherANumbersPeriodicSumSumFloorDifference
public import MathlibExt.NumberTheory.HigherANumbersPeriodicSumSumHigherANumberDeltaEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The lattice-point count for `r = p + 1`

We prove `higherANumberLatticeCount_r_eq_succ`: for `r = p + 1` and every `n ≥ 1`, the
lattice-point count is `(1/2)(τ⁻¹ - γ⁻¹) p ^ (2n) + (1/2)(p - 1)(τ⁻¹ - 1)`.

## Implementation notes

Write `T = τ_D`, `y = τ⁻¹ = d/(p + 1)` and `q(e) = p ^ e / τ = y p ^ e`. For `r = p + 1`,
`γ = p τ`, so the `γ`-cutoff at level `n` is the `τ`-cutoff at level `n - 1`. Proposition 3
(`higherANumberLatticeCount_eq_sums`) writes the count as the difference of two floor sums,
which `sum_floor_difference` evaluates, minus the difference of two `δ` sums, which
Corollary 4 (`sum_higherANumberDelta_eq`) at `x = τ` for levels `n` and `n - 1` evaluates.

Since `q(e + 2) = q(e) + d (p - 1) p ^ e`, everything depends only on the parity of `e`:
`⌊q(e)⌋` is `0` or `T - 1` modulo `T` and `{q(e)}` is `y` or `1 - y`, for `e` even or odd, and for
`e ≥ 1`, `⌊q(e)⌋` is `T p - d` or `d - 1` modulo `T p`. The correction terms are then explicit
up to three sums: `∑_{k=1}^{T-1} {τ k} = (T - 1)/2`, by pairing `k` with `T - k`;
`S = ∑_{k=1}^{d-1} δ₀(k) = (d - d/T)/2`, by pairing `k` with `d - k`
(`higherANumberDelta_reflection`); and `∑_{k=1}^{T p - d} δ₀(k) = T p c - S` with
`c = (1/2)(1 - 1/p)(1 - 1/T)`, since `δ₀(k) = δ₀(T p - d + k)` for `1 ≤ k ≤ d - 1` and
Proposition 2 (`higherANumberDeltaZero_average`) gives the sum over a period. With these
values the terms in `p ^ n` cancel and the rest is `(1/2)(p - 1)(y - 1)` for either parity.

## References

* [Jeremy Booher, Jack Hsieh, Rakesh Rivera, Vincent Tran, James Upton, and Carol Wu,
  *Higher a-Numbers in `ℤ_p`-Towers via Counting Lattice Points*
  (Corollary 7)][booher2026higheranumbers]
-/

open Finset

namespace MetaMathlibExt

namespace HigherANumbersREqSucc

-- `d` is positive and less than `p`, and `τ_D` is positive and divides `d`.
private lemma d_facts (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1) :
    0 < d ∧ d < p ∧ tauDen p d ∣ d ∧ 0 < tauDen p d := by
  have hp : p.Prime := Fact.out
  have hpred : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hpred
  have hdlt : d < p := (Nat.le_of_dvd hpred hd).trans_lt (by omega)
  have hT : tauDen p d ∣ d := (towerTau_mul_integral_iff p d d).mp ⟨(p : ℤ) + 1, by
    rw [towerTau_eq, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hd0.ne')]
    push_cast
    ring⟩
  exact ⟨hd0, hdlt, hT, (towerTau p d).den_pos⟩

private lemma towerTau_pos (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1) : 0 < towerTau p d := by
  rw [towerTau_eq]
  exact div_pos (by positivity) (by exact_mod_cast (d_facts p d hd).1)

-- `γ = p τ` for `r = p + 1`.
private lemma towerGamma_succ (p d : ℕ) :
    towerGamma p d (p + 1) = (p : ℚ) * towerTau p d := by
  rw [towerGamma, towerTau_eq]
  push_cast
  ring

-- `γ = τ + k (p + 1)` with `p - 1 = d k`, so `γ` has the denominator of `τ`.
private lemma towerGamma_succ_eq_add (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1) :
    ∃ k : ℕ, towerGamma p d (p + 1) = towerTau p d + ((k * (p + 1) : ℕ) : ℚ) := by
  have hp : p.Prime := Fact.out
  have hdpos := (d_facts p d hd).1
  obtain ⟨k, hk⟩ := hd
  have hkQ : (p : ℚ) - 1 = d * k := by
    rw [← Nat.cast_one, ← Nat.cast_sub hp.one_le]
    exact_mod_cast hk
  refine ⟨k, ?_⟩
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hdpos.ne'
  rw [towerGamma_succ, towerTau_eq]
  push_cast
  field_simp
  linear_combination hkQ

-- The prime-to-`p` parts of the denominators of `τ` and `γ` are `τ_D`.
private lemma primeToPDen_towerTau (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1) :
    primeToPDen p (towerTau p d) = tauDen p d ∧
      primeToPDen p (towerGamma p d (p + 1)) = tauDen p d := by
  obtain ⟨hd0, hdlt, hT, -⟩ := d_facts p d hd
  have hnot : ¬ p ∣ (towerTau p d).den := fun h =>
    Nat.not_dvd_of_pos_of_lt hd0 hdlt (h.trans hT)
  have h1 : primeToPDen p (towerTau p d) = tauDen p d := by
    simp only [primeToPDen, tauDen, Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hnot,
      pow_zero, Nat.div_one]
  refine ⟨h1, ?_⟩
  obtain ⟨k, hk⟩ := towerGamma_succ_eq_add p d hd
  rw [← h1]
  simp only [primeToPDen, hk, Rat.add_natCast_den]

-- `{γ k} = {τ k}`.
private lemma fract_towerGamma_mul (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1) (k : ℕ) :
    Int.fract (towerGamma p d (p + 1) * k) = Int.fract (towerTau p d * k) := by
  obtain ⟨a, ha⟩ := towerGamma_succ_eq_add p d hd
  rw [ha, add_mul, ← Nat.cast_mul, Int.fract_add_natCast]

-- `q(e + 2) = q(e) + d (p - 1) p ^ e`.
private lemma pow_div_add_two (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1) (e : ℕ) :
    (p : ℚ) ^ (e + 2) / towerTau p d =
      (p : ℚ) ^ e / towerTau p d + ((d * (p - 1) * p ^ e : ℕ) : ℚ) := by
  have hp : p.Prime := Fact.out
  have hd0 := (d_facts p d hd).1
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd0.ne'
  have hp1 : (p : ℚ) + 1 ≠ 0 := by positivity
  rw [towerTau_eq, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_pow,
    Nat.cast_one]
  field_simp
  ring

-- `q(0) = y` and `q(1) = (d - 1) + (1 - y)`, with `0 < y < 1`.
private lemma pow_div_zero_one (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1) :
    ⌊(p : ℚ) ^ 0 / towerTau p d⌋₊ = 0 ∧
      Int.fract ((p : ℚ) ^ 0 / towerTau p d) = (towerTau p d)⁻¹ ∧
      ⌊(p : ℚ) ^ 1 / towerTau p d⌋₊ = d - 1 ∧
      Int.fract ((p : ℚ) ^ 1 / towerTau p d) = 1 - (towerTau p d)⁻¹ := by
  have hp : p.Prime := Fact.out
  obtain ⟨hd0, hdlt, -, -⟩ := d_facts p d hd
  have hdQ : (1 : ℚ) ≤ d := by exact_mod_cast hd0
  have hdp : (d : ℚ) + 1 ≤ p := by exact_mod_cast hdlt
  have hp1 : (0 : ℚ) < (p : ℚ) + 1 := by positivity
  have hy : (towerTau p d)⁻¹ = (d : ℚ) / ((p : ℚ) + 1) := by rw [towerTau_eq, inv_div]
  have hy0 : 0 < (towerTau p d)⁻¹ := by rw [hy]; positivity
  have hy1 : (towerTau p d)⁻¹ < 1 := by
    rw [hy, div_lt_one hp1]
    linarith
  have hq0 : (p : ℚ) ^ 0 / towerTau p d = (towerTau p d)⁻¹ := by rw [pow_zero, one_div]
  have hq1 : (p : ℚ) ^ 1 / towerTau p d = ((d - 1 : ℕ) : ℚ) + (1 - (towerTau p d)⁻¹) := by
    rw [pow_one, div_eq_mul_inv, hy, Nat.cast_sub hd0, Nat.cast_one]
    field_simp
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hq0, Nat.floor_eq_zero]
    exact hy1
  · rw [hq0, Int.fract_eq_self.mpr ⟨hy0.le, hy1⟩]
  · rw [hq1, add_comm, Nat.floor_add_natCast (by linarith),
      Nat.floor_eq_zero.mpr (by linarith), zero_add]
  · rw [hq1, add_comm, Int.fract_add_natCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]

private lemma add_mod_of_dvd {m N : ℕ} (x : ℕ) (h : m ∣ N) : (x + N) % m = x % m := by
  obtain ⟨c, rfl⟩ := h
  exact Nat.add_mul_mod_self_left x m c

private lemma pred_mod_of_dvd {T d : ℕ} (hT : 0 < T) (hd : 0 < d) (h : T ∣ d) :
    (d - 1) % T = T - 1 := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by
    have : a ≠ 0 := by rintro rfl; simp at hd
    omega⟩
  rw [Nat.mul_succ, Nat.add_sub_assoc hT, add_comm, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by omega)]

-- By parity: `⌊q(e)⌋ mod τ_D` and `{q(e)}`.
private lemma pow_div_parity (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1) (j : ℕ) :
    ⌊(p : ℚ) ^ (2 * j) / towerTau p d⌋₊ % tauDen p d = 0 ∧
      Int.fract ((p : ℚ) ^ (2 * j) / towerTau p d) = (towerTau p d)⁻¹ ∧
      ⌊(p : ℚ) ^ (2 * j + 1) / towerTau p d⌋₊ % tauDen p d = tauDen p d - 1 ∧
      Int.fract ((p : ℚ) ^ (2 * j + 1) / towerTau p d) = 1 - (towerTau p d)⁻¹ := by
  obtain ⟨hd0, -, hT, hT0⟩ := d_facts p d hd
  obtain ⟨f0, g0, f1, g1⟩ := pow_div_zero_one p d hd
  have hnonneg (e : ℕ) : 0 ≤ (p : ℚ) ^ e / towerTau p d :=
    div_nonneg (by positivity) (towerTau_pos p d hd).le
  have hstep (e : ℕ) :
      ⌊(p : ℚ) ^ (e + 2) / towerTau p d⌋₊ % tauDen p d =
          ⌊(p : ℚ) ^ e / towerTau p d⌋₊ % tauDen p d ∧
        Int.fract ((p : ℚ) ^ (e + 2) / towerTau p d) =
          Int.fract ((p : ℚ) ^ e / towerTau p d) := by
    rw [pow_div_add_two p d hd e, Nat.floor_add_natCast (hnonneg e), Int.fract_add_natCast]
    exact ⟨add_mod_of_dvd _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hT _) _), rfl⟩
  induction j with
  | zero =>
    refine ⟨?_, by simpa using g0, ?_, by simpa using g1⟩
    · simp only [mul_zero]
      rw [f0, Nat.zero_mod]
    · simp only [mul_zero, zero_add]
      rw [f1, pred_mod_of_dvd hT0 hd0 hT]
  | succ j ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    have e1 : 2 * (j + 1) = 2 * j + 2 := by ring
    have e2 : 2 * j + 2 + 1 = 2 * j + 1 + 2 := by ring
    rw [e1, e2, (hstep _).1, (hstep _).2, (hstep _).1, (hstep _).2]
    exact ⟨i1, i2, i3, i4⟩

-- `d (p - 1) ≡ τ_D p - d (mod τ_D p)`, since `τ_D` divides `d`.
private lemma mul_pred_mod (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1) :
    d * (p - 1) % (tauDen p d * p) = tauDen p d * p - d := by
  have hp : p.Prime := Fact.out
  obtain ⟨hd0, hdlt, ⟨a, ha⟩, hT0⟩ := d_facts p d hd
  set T := tauDen p d
  have ha0 : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at ha; omega)
  have hTp : d ≤ T * p := by
    have : p ≤ T * p := Nat.le_mul_of_pos_left p hT0
    omega
  have hTa : T * a ≤ T * p := by rw [← ha]; exact hTp
  have key : d * (p - 1) = (T * p - d) + T * p * (a - 1) := by
    rw [ha]
    zify [hp.one_le, hTa, ha0]
    ring
  rw [key, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

-- By parity, for `e ≥ 1`: `⌊q(e)⌋ mod τ_D p`.
private lemma pow_div_mod_tauDen_mul (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1) (j : ℕ) :
    ⌊(p : ℚ) ^ (2 * j + 1) / towerTau p d⌋₊ % (tauDen p d * p) = d - 1 ∧
      ⌊(p : ℚ) ^ (2 * j + 1 + 1) / towerTau p d⌋₊ % (tauDen p d * p) = tauDen p d * p - d := by
  have hp : p.Prime := Fact.out
  obtain ⟨hd0, hdlt, hT, hT0⟩ := d_facts p d hd
  obtain ⟨f0, -, f1, -⟩ := pow_div_zero_one p d hd
  have hTp : p ≤ tauDen p d * p := Nat.le_mul_of_pos_left p hT0
  have hnonneg (e : ℕ) : 0 ≤ (p : ℚ) ^ e / towerTau p d :=
    div_nonneg (by positivity) (towerTau_pos p d hd).le
  have hstep (e : ℕ) (he : 1 ≤ e) :
      ⌊(p : ℚ) ^ (e + 2) / towerTau p d⌋₊ % (tauDen p d * p) =
          ⌊(p : ℚ) ^ e / towerTau p d⌋₊ % (tauDen p d * p) := by
    rw [pow_div_add_two p d hd e, Nat.floor_add_natCast (hnonneg e)]
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    apply add_mod_of_dvd
    rw [show d * (p - 1) * p ^ (e' + 1) = (p - 1) * (d * p ^ (e' + 1)) by ring]
    exact Dvd.dvd.mul_left (Nat.mul_dvd_mul hT (dvd_pow_self p (Nat.succ_ne_zero e'))) _
  have h2 : ⌊(p : ℚ) ^ 2 / towerTau p d⌋₊ = d * (p - 1) := by
    have := pow_div_add_two p d hd 0
    rw [zero_add] at this
    rw [this, Nat.floor_add_natCast (hnonneg 0), f0, pow_zero, mul_one, zero_add]
  induction j with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [mul_zero, zero_add, f1, Nat.mod_eq_of_lt (by omega)]
    · change ⌊(p : ℚ) ^ 2 / towerTau p d⌋₊ % (tauDen p d * p) = tauDen p d * p - d
      rw [h2, mul_pred_mod p d hd]
  | succ j ih =>
    have e1 : 2 * (j + 1) + 1 = 2 * j + 1 + 2 := by ring
    have e2 : 2 * j + 1 + 2 + 1 = 2 * j + 1 + 1 + 2 := by ring
    rw [e1, e2, hstep _ (by omega), hstep _ (by omega)]
    exact ih

-- `∑_{k=1}^{τ_D - 1} {τ k} = (τ_D - 1)/2`, by pairing `k` with `τ_D - k`. This repeats the
-- argument of the private `sum_fract_period` of
-- `MathlibExt.NumberTheory.HigherANumbersPeriodicSumSumFloorDifference`.
private lemma sum_fract_towerTau (p d : ℕ) :
    2 * ∑ k ∈ Icc 1 (tauDen p d - 1), Int.fract (towerTau p d * k) = (tauDen p d : ℚ) - 1 := by
  set x := towerTau p d
  change 2 * ∑ k ∈ Icc 1 (x.den - 1), Int.fract (x * k) = (x.den : ℚ) - 1
  have hpos := Rat.den_pos x
  have hne (i : ℕ) (hi : 0 < i) (hlt : i < x.den) : Int.fract (x * i) ≠ 0 := by
    intro h
    obtain ⟨z, hz⟩ := Int.fract_eq_zero_iff.mp h
    have heq : (x.num : ℚ) * i = (z : ℚ) * x.den := by
      calc
        (x.num : ℚ) * i = (x * i) * x.den := by rw [← Rat.mul_den_eq_num]; ring
        _ = (z : ℚ) * x.den := by rw [← hz]
    have hdiv : (x.den : ℤ) ∣ x.num * i := ⟨z, by exact_mod_cast heq.trans (mul_comm _ _)⟩
    have hnat : x.den ∣ x.num.natAbs * i := by
      simpa [Int.natAbs_mul] using (Int.natAbs_dvd_natAbs.mpr hdiv)
    exact Nat.not_dvd_of_pos_of_lt hi hlt (x.reduced.symm.dvd_of_dvd_mul_left hnat)
  have href (i : ℕ) (hi : 1 ≤ i) (hlt : i < x.den) :
      Int.fract (x * i) + Int.fract (x * (x.den - i : ℕ)) = 1 := by
    have heq : x * (x.den - i : ℕ) = - (x * i) + (x.num : ℚ) := by
      rw [Nat.cast_sub hlt.le, mul_sub, Rat.mul_den_eq_num]
      ring
    rw [heq, Int.fract_add_intCast, Int.fract_neg (hne i (by omega) hlt)]
    ring
  have hIcc (f : ℕ → ℚ) (m : ℕ) : ∑ k ∈ Icc 1 m, f k = ∑ k ∈ range m, f (k + 1) := by
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    simp [add_comm]
  rw [hIcc]
  have hrefl : ∑ k ∈ range (x.den - 1), Int.fract (x * ((x.den - 1 - 1 - k + 1 : ℕ) : ℚ)) =
      ∑ k ∈ range (x.den - 1), Int.fract (x * ((k + 1 : ℕ) : ℚ)) :=
    sum_range_reflect (fun k => Int.fract (x * ((k + 1 : ℕ) : ℚ))) (x.den - 1)
  have hpair : ∑ k ∈ range (x.den - 1),
      (Int.fract (x * ((k + 1 : ℕ) : ℚ)) +
        Int.fract (x * ((x.den - 1 - 1 - k + 1 : ℕ) : ℚ))) = ∑ k ∈ range (x.den - 1), (1 : ℚ) := by
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    rw [show x.den - 1 - 1 - k + 1 = x.den - (k + 1) by omega]
    exact href (k + 1) (by omega) (by omega)
  rw [sum_add_distrib, hrefl, sum_const, card_range, nsmul_eq_mul, mul_one,
    Nat.cast_sub hpos, Nat.cast_one] at hpair
  linarith

-- `δ₀(k) = δ₀(τ_D p - d + k)` for `1 ≤ k < d`, from both reflections of `δ`.
private lemma deltaZero_shift (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k < d) :
    higherANumberDeltaZero p d k = higherANumberDeltaZero p d (tauDen p d * p - d + k) := by
  have hp : p.Prime := Fact.out
  obtain ⟨hd0, hdlt, hT, hT0⟩ := d_facts p d hd
  obtain ⟨r1, r2, r3, r4⟩ := higherANumberDelta_reflection p d hd
  set T := tauDen p d
  have hTp : p ≤ T * p := Nat.le_mul_of_pos_left p hT0
  set i := d - k with hi
  have hik : k = d - i := by omega
  have hTpi : T * p - d + k = T * p - i := by omega
  have hpi : ¬ p ∣ i := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hpk : ¬ p ∣ k := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hpTi : ¬ p ∣ T * p - i := fun h => hpi (by
    have h' := Nat.dvd_sub (dvd_mul_left p T) h
    rwa [Nat.sub_sub_self (by omega)] at h')
  rw [hTpi, higherANumberDeltaZero_eq_of_not_dvd hpk, higherANumberDeltaZero_eq_of_not_dvd hpTi]
  by_cases hTi : T ∣ i
  · have e1 := (r2 i (by omega) hpi hTi).2
    have hTk : T ∣ k := by
      rw [hik]
      exact Nat.dvd_sub hT hTi
    rw [e1, r4 k hk hpk hTk]
  · have e1 := r1 i (by omega) hpi hTi
    have e2 := r3 i (by omega) hpi hTi
    rw [← hik] at e2
    omega

private lemma sum_Icc_eq_sum_range (f : ℕ → ℚ) (m : ℕ) :
    ∑ k ∈ Icc 1 m, f k = ∑ k ∈ range m, f (k + 1) := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  simp [add_comm]

-- The sums of `δ₀` over `1 ≤ k ≤ d - 1` and `1 ≤ k ≤ τ_D p - d` add up to the sum over a period.
private lemma sum_deltaZero_split (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1) :
    (∑ k ∈ Icc 1 (d - 1), (higherANumberDeltaZero p d k : ℚ)) +
        ∑ k ∈ Icc 1 (tauDen p d * p - d), (higherANumberDeltaZero p d k : ℚ) =
      ∑ k ∈ Icc 1 (tauDen p d * p), (higherANumberDeltaZero p d k : ℚ) := by
  obtain ⟨hd0, hdlt, -, hT0⟩ := d_facts p d hd
  have hTp : p ≤ tauDen p d * p := Nat.le_mul_of_pos_left p hT0
  have hsplit : tauDen p d * p = (tauDen p d * p - d) + (d - 1) + 1 := by omega
  have hR : ∑ k ∈ range (tauDen p d * p), (higherANumberDeltaZero p d (k + 1) : ℚ) =
      ∑ k ∈ range (tauDen p d * p - d), (higherANumberDeltaZero p d (k + 1) : ℚ) +
        ∑ k ∈ range (d - 1), (higherANumberDeltaZero p d ((tauDen p d * p - d) + k + 1) : ℚ) +
        (higherANumberDeltaZero p d ((tauDen p d * p - d) + (d - 1) + 1) : ℚ) := by
    conv_lhs => rw [hsplit]
    rw [sum_range_succ, sum_range_add]
  have hlast : higherANumberDeltaZero p d ((tauDen p d * p - d) + (d - 1) + 1) = 0 := by
    rw [← hsplit]
    exact higherANumberDeltaZero_eq_zero_of_dvd (dvd_mul_left p _)
  have hmid :
      ∑ k ∈ range (d - 1), (higherANumberDeltaZero p d ((tauDen p d * p - d) + k + 1) : ℚ) =
        ∑ k ∈ range (d - 1), (higherANumberDeltaZero p d (k + 1) : ℚ) := by
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    rw [deltaZero_shift p d hd (k := k + 1) (by omega) (by omega), add_assoc]
  rw [sum_Icc_eq_sum_range, sum_Icc_eq_sum_range, sum_Icc_eq_sum_range, hR, hlast, hmid]
  push_cast
  ring

-- `2 ∑_{k=1}^{d-1} δ₀(k) = d - d/τ_D`, by pairing `k` with `d - k`.
private lemma two_mul_sum_deltaZero (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1) :
    2 * ∑ k ∈ Icc 1 (d - 1), (higherANumberDeltaZero p d k : ℚ) =
      (d : ℚ) * (1 - 1 / (tauDen p d : ℚ)) := by
  have hp : p.Prime := Fact.out
  obtain ⟨hd0, hdlt, ⟨a, ha⟩, hT0⟩ := d_facts p d hd
  obtain ⟨-, -, r3, r4⟩ := higherANumberDelta_reflection p d hd
  set T := tauDen p d with hT_def
  have hpk (k : ℕ) (hk1 : 1 ≤ k) (hk : k < d) : ¬ p ∣ k :=
    Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  -- Each pair `k, d - k` contributes `1` when `τ_D ∤ k` and `0` otherwise.
  have hpair (k : ℕ) (hk1 : 1 ≤ k) (hk : k < d) :
      (higherANumberDeltaZero p d k : ℚ) + higherANumberDeltaZero p d (d - k) =
        if T ∣ k then 0 else 1 := by
    rw [higherANumberDeltaZero_eq_of_not_dvd (hpk k hk1 hk),
      higherANumberDeltaZero_eq_of_not_dvd (hpk (d - k) (by omega) (by omega))]
    split_ifs with hTk
    · have hTdk : T ∣ d - k := Nat.dvd_sub ⟨a, ha⟩ hTk
      rw [r4 k hk (hpk k hk1 hk) hTk, r4 (d - k) (by omega) (hpk (d - k) (by omega) (by omega))
        hTdk]
      norm_num
    · exact_mod_cast r3 k hk (hpk k hk1 hk) hTk
  have hrefl : ∑ k ∈ range (d - 1), (higherANumberDeltaZero p d (d - 1 - 1 - k + 1) : ℚ) =
      ∑ k ∈ range (d - 1), (higherANumberDeltaZero p d (k + 1) : ℚ) :=
    sum_range_reflect (fun k => (higherANumberDeltaZero p d (k + 1) : ℚ)) (d - 1)
  have hsum : ∑ k ∈ range (d - 1),
      ((higherANumberDeltaZero p d (k + 1) : ℚ) + higherANumberDeltaZero p d (d - 1 - 1 - k + 1)) =
      ∑ k ∈ range (d - 1), (if T ∣ k + 1 then (0 : ℚ) else 1) := by
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    rw [show d - 1 - 1 - k + 1 = d - (k + 1) by omega]
    exact hpair (k + 1) (by omega) (by omega)
  rw [sum_add_distrib, hrefl] at hsum
  -- Count the `k ≤ d - 1` with `τ_D ∤ k`: all but the `a - 1` multiples `T, 2T, …, (a - 1)T`.
  have hcount : ∑ k ∈ range (d - 1), (if T ∣ k + 1 then (0 : ℚ) else 1) = (d : ℚ) - a := by
    have hfilter : ∑ k ∈ range (d - 1), (if T ∣ k + 1 then (0 : ℚ) else 1) =
        ∑ k ∈ Icc 1 (d - 1), (if T ∣ k then (0 : ℚ) else 1) := by
      rw [sum_Icc_eq_sum_range]
    rw [hfilter]
    have hall : ∑ k ∈ Icc 1 d, (if T ∣ k then (0 : ℚ) else 1) =
        ∑ k ∈ Icc 1 (d - 1), (if T ∣ k then (0 : ℚ) else 1) := by
      have hI : Icc 1 d = insert d (Icc 1 (d - 1)) := by
        ext x
        simp only [mem_Icc, mem_insert]
        omega
      rw [hI, sum_insert (by simp only [mem_Icc]; omega)]
      simp only [show T ∣ d from ⟨a, ha⟩, ↓reduceIte, zero_add]
    rw [← hall, sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_one]
    have hc : ((Icc 1 d).filter (fun k => ¬ T ∣ k)).card = d - a := by
      have hIoc : Icc 1 d = Ioc 0 d := by
        ext x
        simp only [mem_Icc, mem_Ioc]
        omega
      have hdiv := Nat.Ioc_filter_dvd_card_eq_div d T
      have hsplit := card_filter_add_card_filter_not (s := Icc 1 d) (fun k => T ∣ k)
      rw [hIoc] at hsplit ⊢
      rw [hdiv, Nat.card_Ioc, ha, Nat.mul_div_cancel_left a hT0] at hsplit
      rw [ha]
      omega
    have had : a ≤ d := by
      rw [ha]
      exact Nat.le_mul_of_pos_left a hT0
    rw [hc, Nat.cast_sub had]
  rw [hcount] at hsum
  have hTQ : (T : ℚ) ≠ 0 := by exact_mod_cast hT0.ne'
  have hdQ : (d : ℚ) = T * a := by exact_mod_cast ha
  have hinv : (T : ℚ) * (1 / T) = 1 := mul_one_div_cancel hTQ
  have hrhs : (d : ℚ) * (1 - 1 / (T : ℚ)) = d - a := by
    rw [hdQ]
    linear_combination (-(a : ℚ)) * hinv
  rw [hrhs, sum_Icc_eq_sum_range]
  linarith

end HigherANumbersREqSucc

open HigherANumbersREqSucc in
/-- **The lattice-point count for $r = p + 1$.** Let $p$ be a prime and $d$ a natural number
dividing $p - 1$. Put $\tau = (p + 1)/d$ and $\gamma = ((p - 1)(p + 1) + (p + 1))/d$, the value
at $r = p + 1$ of $\gamma = ((p - 1) r + (p + 1))/d$, and write $a^{p+1}(X_n)$ for the
lattice-point expression of Theorem 1 with $r = p + 1$. Then for every $n \ge 1$,
$$
a^{p+1}(X_n) = \tfrac12 (\tau^{-1} - \gamma^{-1}) p^{2n} + \tfrac12 (p - 1)(\tau^{-1} - 1).
$$

In the paper's terms: for $r = p + 1$ the linear coefficient $\lambda_r$ vanishes, and the
periodic part $\nu_r(n) = \tfrac12 (p - 1)(\tau^{-1} - 1)$ is constant (minimal period $1$) for
$n \ge 1$.

Source: Jeremy Booher, Jack Hsieh, Rakesh Rivera, Vincent Tran, James Upton, and Carol Wu,
*Higher a-Numbers in `ℤ_p`-Towers via Counting Lattice Points*, INTEGERS 26 (2026), Article A78,
Corollary 7 (`integers-2026-A78-cor-7`). -/
public theorem higherANumberLatticeCount_r_eq_succ (p d : ℕ) [Fact p.Prime]
    (hd : d ∣ p - 1) (n : ℕ) (hn : 1 ≤ n) :
    higherANumberLatticeCount p d (p + 1) n =
      1 / 2 * ((towerTau p d)⁻¹ - (towerGamma p d (p + 1))⁻¹) * (p : ℚ) ^ (2 * n) +
        1 / 2 * ((p : ℚ) - 1) * ((towerTau p d)⁻¹ - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : p.Prime := Fact.out
  obtain ⟨hd0, hdlt, -, hT0⟩ := d_facts p d hd
  have hτ := towerTau_pos p d hd
  have hτ1 : 1 ≤ towerTau p d := by
    rw [towerTau_eq, le_div_iff₀ (by exact_mod_cast hd0)]
    have : (d : ℚ) + 1 ≤ p := by exact_mod_cast hdlt
    linarith
  have hγ := towerGamma_succ p d
  obtain ⟨hDτ, hDγ⟩ := primeToPDen_towerTau p d hd
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hτ0 : towerTau p d ≠ 0 := hτ.ne'
  -- The `γ`-cutoff and fractional part at level `m + 1` are the `τ` ones at level `m`.
  have hqγ : (p : ℚ) ^ (m + 1) / towerGamma p d (p + 1) = (p : ℚ) ^ m / towerTau p d := by
    rw [hγ, pow_succ]
    field_simp
  -- `τ⁻¹ p ^ e` is `p ^ e / τ`.
  have hinv (e : ℕ) : (towerTau p d)⁻¹ * (p : ℚ) ^ e = (p : ℚ) ^ e / towerTau p d := by
    rw [div_eq_inv_mul]
  rw [(higherANumberLatticeCount_eq_sums p d hd (p + 1) (m + 1)).2,
    sum_floor_difference p d hd (p + 1) (m + 1), hqγ,
    sum_higherANumberDelta_eq p d hd hτ1 (m + 1), sum_higherANumberDelta_eq p d hd hτ1 m,
    sum_range_succ (fun e => Int.fract ((towerTau p d)⁻¹ * (p : ℚ) ^ e)) (m + 1),
    sum_range_succ (fun e => deltaZeroSumCorrection p d (towerTau p d)⁻¹ e) (m + 1),
    floorSumCorrection, floorSumCorrection, hDτ, hDγ, hqγ, hinv]
  simp only [fract_towerGamma_mul p d hd]
  -- The sums of `δ₀` over `1 ≤ k ≤ d - 1` and `1 ≤ k ≤ τ_D p - d`.
  have hS1 := two_mul_sum_deltaZero p d hd
  have hTpQ : ((tauDen p d : ℚ) * p) ≠ 0 := by
    have : (0 : ℚ) < (tauDen p d : ℚ) * p := by
      have h1 : (0 : ℚ) < tauDen p d := by exact_mod_cast hT0
      have h2 : (0 : ℚ) < p := by exact_mod_cast hp.pos
      positivity
    exact this.ne'
  have hS12 : (∑ k ∈ Icc 1 (d - 1), (higherANumberDeltaZero p d k : ℚ)) +
      ∑ k ∈ Icc 1 (tauDen p d * p - d), (higherANumberDeltaZero p d k : ℚ) =
      ((tauDen p d : ℚ) * p) * (1 / 2 * (1 - 1 / (p : ℚ)) * (1 - 1 / (tauDen p d : ℚ))) := by
    rw [sum_deltaZero_split p d hd]
    have h := higherANumberDeltaZero_average p d hd
    rw [div_eq_iff hTpQ] at h
    rw [h]
    ring
  have hTpd : d ≤ tauDen p d * p := by
    have : p ≤ tauDen p d * p := Nat.le_mul_of_pos_left p hT0
    omega
  have hF1 (j : ℕ) : deltaZeroSumCorrection p d (towerTau p d)⁻¹ (2 * j + 1) =
      ∑ k ∈ Icc 1 (d - 1), (higherANumberDeltaZero p d k : ℚ) -
        ((d : ℚ) - 1) * (1 / 2 * (1 - 1 / (p : ℚ)) * (1 - 1 / (tauDen p d : ℚ))) := by
    rw [deltaZeroSumCorrection, hinv, (pow_div_mod_tauDen_mul p d hd j).1, sum_sub_distrib,
      sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel, Nat.cast_sub hd0, Nat.cast_one]
  have hF2 (j : ℕ) : deltaZeroSumCorrection p d (towerTau p d)⁻¹ (2 * j + 1 + 1) =
      ∑ k ∈ Icc 1 (tauDen p d * p - d), (higherANumberDeltaZero p d k : ℚ) -
        ((tauDen p d : ℚ) * p - d) * (1 / 2 * (1 - 1 / (p : ℚ)) * (1 - 1 / (tauDen p d : ℚ))) := by
    rw [deltaZeroSumCorrection, hinv, (pow_div_mod_tauDen_mul p d hd j).2, sum_sub_distrib,
      sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel, Nat.cast_sub hTpd, Nat.cast_mul]
  -- `∑_{k=1}^{τ_D - 1} ({τ k} - (1/2)(1 - 1/τ_D)) = (1/2)(1 - 1/τ_D)`.
  have hTQ : (tauDen p d : ℚ) ≠ 0 := by exact_mod_cast hT0.ne'
  have hG : ∑ k ∈ Icc 1 (tauDen p d - 1),
      (Int.fract (towerTau p d * k) - 1 / 2 * (1 - 1 / (tauDen p d : ℚ))) =
      1 / 2 * (1 - 1 / (tauDen p d : ℚ)) := by
    have h := sum_fract_towerTau p d
    rw [sum_sub_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel,
      Nat.cast_sub hT0, Nat.cast_one]
    field_simp
    linear_combination (tauDen p d : ℚ) * h
  have hempty : ∀ f : ℕ → ℚ, ∑ k ∈ Icc 1 0, f k = 0 := fun f => by simp
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd0.ne'
  have hp1Q : (p : ℚ) + 1 ≠ 0 := by positivity
  rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
  · -- `n = 2 j + 1` is odd.
    obtain ⟨a1, a2, a3, a4⟩ := pow_div_parity p d hd j
    rw [a1, a2, a3, a4, hF1 j, hempty, hG]
    generalize ∑ k ∈ Icc 1 (d - 1), (higherANumberDeltaZero p d k : ℚ) = S1 at hS1 ⊢
    have hS1v : S1 = (d : ℚ) * (1 - 1 / (tauDen p d : ℚ)) / 2 := by linarith
    subst hS1v
    rw [hγ, towerTau_eq]
    field_simp
    ring
  · -- `n = 2 j + 2` is even.
    obtain ⟨-, -, a3, a4⟩ := pow_div_parity p d hd j
    have hpar := pow_div_parity p d hd (j + 1)
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring] at hpar
    obtain ⟨b1, b2, -, -⟩ := hpar
    rw [b1, b2, a3, a4, hF2 j, hempty, hG]
    generalize ∑ k ∈ Icc 1 (d - 1), (higherANumberDeltaZero p d k : ℚ) = S1 at hS1 hS12 ⊢
    generalize ∑ k ∈ Icc 1 (tauDen p d * p - d), (higherANumberDeltaZero p d k : ℚ) = S2
      at hS12 ⊢
    have hS1v : S1 = (d : ℚ) * (1 - 1 / (tauDen p d : ℚ)) / 2 := by linarith
    have hS2v : S2 = ((tauDen p d : ℚ) * p) * (1 / 2 * (1 - 1 / (p : ℚ)) *
        (1 - 1 / (tauDen p d : ℚ))) - S1 := by linarith
    subst hS2v
    subst hS1v
    rw [hγ, towerTau_eq]
    field_simp
    ring

end MetaMathlibExt
