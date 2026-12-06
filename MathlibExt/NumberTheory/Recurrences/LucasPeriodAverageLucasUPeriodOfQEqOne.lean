/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverage
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Period and restricted period of Lucas sequences with `Q = 1`

The Lucas addition formula `U_{m+n+1} = U_{m+1} U_{n+1} - Q U_m U_n` and the period
dichotomy for `Q = 1`: the Lucas period is the restricted period or twice it, and over an
odd prime power with even restricted period it is twice it. Cassini's identity makes the
restricted-period multiplier square to one, so the period divides twice the restricted period;
for an odd prime power, an even restricted period would halve to a smaller return unless the
period is doubled.

## References

* Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
  Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Corollary 3.2,
  https://math.colgate.edu/~integers/y36/y36.pdf.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Addition formula for the Lucas sequence.** For Lucas sequence parameters $(P, Q)$ and
natural numbers $m$ and $n$, $U_{m+n+1} = U_{m+1} U_{n+1} - Q U_m U_n$. -/
private theorem lucasU_add (params : LucasSequenceParams) (m n : ℕ) :
    lucasU params (m + n + 1) = lucasU params (m + 1) * lucasU params (n + 1) -
      params.q * lucasU params m * lucasU params n := by
  induction n generalizing m with
  | zero =>
    simp only [Nat.add_zero, Nat.zero_add, lucasU_one, lucasU_zero, mul_one, mul_zero,
      sub_zero]
  | succ n ih =>
    have e : m + (n + 1) + 1 = (m + 1) + n + 1 := by omega
    have e2 : (m + 1) + 1 = m + 2 := by omega
    have e3 : n + 1 + 1 = n + 2 := by omega
    rw [e, e3]
    have h1 := ih (m + 1)
    rw [e2] at h1
    have hm := lucasU_add_two params m
    have hn := lucasU_add_two params n
    linear_combination h1 + lucasU params (n + 1) * hm - lucasU params (m + 1) * hn

/-- **Period and restricted period of Lucas sequences with $Q = 1$.** Let $U$ be the Lucas
sequence with integer parameters $P$ and $Q = 1$, where the pair $(P, Q)$ is nondegenerate, and
write $\pi(m)$ and $\rho(m)$ for the period and the restricted period of $U$ modulo $m$. Let
$m \ge 2$. Then $\pi(m) = \rho(m)$ or $\pi(m) = 2\rho(m)$, and if $m = \ell^i$ for an odd prime
$\ell$ and some $i \ge 1$ and $\rho(m)$ is even, then $\pi(m) = 2\rho(m)$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Corollary 3.2
(`integers-2024-A36-cor-3-2`). -/
public theorem lucasUPeriod_of_q_eq_one (params : LucasSequenceParams)
    (hq : params.q = 1) (hnd : IsNondegenerateLucasPair params.p params.q) (m : ℕ) (hm : 2 ≤ m) :
    (lucasUPeriod params m = lucasURestrictedPeriod params m ∨
      lucasUPeriod params m = 2 * lucasURestrictedPeriod params m) ∧
    ∀ ℓ i : ℕ, ℓ.Prime → ℓ ≠ 2 → 1 ≤ i → m = ℓ ^ i →
      Even (lucasURestrictedPeriod params m) →
        lucasUPeriod params m = 2 * lucasURestrictedPeriod params m
    := by
  -- Retain the source hypothesis even though the recurrence argument does not require it.
  have _ := hnd
  have hmpos : 0 < m := by omega
  have hcop : IsCoprime (m : ℤ) params.q := by rw [hq]; exact isCoprime_one_right
  obtain ⟨hπpos, hρpos, -, hρmult⟩ :=
    lucasUPeriod_isPeriod_of_secondOrder params m hmpos hcop _ (lucasU_add_two params)
  have hρzero : (m : ℤ) ∣ lucasU params (lucasURestrictedPeriod params m) := by
    simpa only [Nat.zero_add, lucasU_zero, mul_zero, Int.modEq_zero_iff_dvd] using hρmult 0
  have hcassρ := lucasU_cassini params (lucasURestrictedPeriod params m)
  rw [hq, one_pow] at hcassρ
  have hMsq : (m : ℤ) ∣ lucasU params (lucasURestrictedPeriod params m + 1) ^ 2 - 1 := by
    have heq : lucasU params (lucasURestrictedPeriod params m + 1) ^ 2 - 1 =
        lucasU params (lucasURestrictedPeriod params m) *
          lucasU params (lucasURestrictedPeriod params m + 2) := by
      linear_combination hcassρ
    rw [heq]
    exact dvd_mul_of_dvd_left hρzero _
  have hπdvd : lucasUPeriod params m ∣ 2 * lucasURestrictedPeriod params m := by
    rw [lucasUPeriod_dvd_iff]
    refine ⟨?_, ?_⟩
    · have h := hρmult (lucasURestrictedPeriod params m)
      rw [show lucasURestrictedPeriod params m + lucasURestrictedPeriod params m =
        2 * lucasURestrictedPeriod params m from by omega] at h
      have h0 : lucasU params (lucasURestrictedPeriod params m + 1) *
          lucasU params (lucasURestrictedPeriod params m) ≡ 0 [ZMOD m] :=
        Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hρzero _)
      exact Int.modEq_zero_iff_dvd.mp (h.trans h0)
    · have h := hρmult (lucasURestrictedPeriod params m + 1)
      rw [show lucasURestrictedPeriod params m + 1 + lucasURestrictedPeriod params m =
        2 * lucasURestrictedPeriod params m + 1 from by omega] at h
      rw [Int.modEq_iff_dvd] at h
      have hsq : (m : ℤ) ∣ lucasU params (lucasURestrictedPeriod params m + 1) *
          lucasU params (lucasURestrictedPeriod params m + 1) - 1 := by
        have hsqeq : lucasU params (lucasURestrictedPeriod params m + 1) *
            lucasU params (lucasURestrictedPeriod params m + 1) - 1 =
            lucasU params (lucasURestrictedPeriod params m + 1) ^ 2 - 1 := by ring
        rw [hsqeq]
        exact hMsq
      have hsub := dvd_sub hsq h
      have heq : (lucasU params (lucasURestrictedPeriod params m + 1) *
          lucasU params (lucasURestrictedPeriod params m + 1) - 1) -
          (lucasU params (lucasURestrictedPeriod params m + 1) *
            lucasU params (lucasURestrictedPeriod params m + 1) -
            lucasU params (2 * lucasURestrictedPeriod params m + 1)) =
          lucasU params (2 * lucasURestrictedPeriod params m + 1) - 1 := by ring
      rw [heq] at hsub
      exact hsub
  have hρπ : lucasURestrictedPeriod params m ≤ lucasUPeriod params m := by
    obtain ⟨hπzero, hπone⟩ :=
      (lucasUPeriod_dvd_iff params m (lucasUPeriod params m)).mp dvd_rfl
    refine lucasURestrictedPeriod_le_of_return params m _ hπpos hπzero ?_
    simpa only [sub_add_cancel] using IsCoprime.add_one_left_of_dvd hπone
  have hmain : lucasUPeriod params m = lucasURestrictedPeriod params m ∨
      lucasUPeriod params m = 2 * lucasURestrictedPeriod params m := by
    obtain ⟨k, hk⟩ := hπdvd
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hk
      omega
    have hk1 : 1 ≤ k := by omega
    have hk2 : k ≤ 2 := by
      have hle : lucasUPeriod params m * k ≤ lucasUPeriod params m * 2 := by
        rw [← hk]
        omega
      exact Nat.le_of_mul_le_mul_left hle hπpos
    have hkk : k = 1 ∨ k = 2 := by omega
    rcases hkk with rfl | rfl
    · right
      omega
    · left
      omega
  refine ⟨hmain, fun ℓ i hℓ hℓ2 hi hmℓ hρeven => ?_⟩
  rcases hmain with hπρ | hπρ
  · exfalso
    obtain ⟨t, ht⟩ := hρeven
    have ht1 : 1 ≤ t := by omega
    have htt : t < lucasURestrictedPeriod params m := by omega
    have hadd_even := lucasU_add params t (t - 1)
    have e0 : t + (t - 1) + 1 = t + t := by omega
    have e1 : t - 1 + 1 = t := by omega
    rw [e0, e1, hq] at hadd_even
    have hadd_odd := lucasU_add params t t
    rw [hq] at hadd_odd
    have hcass_t := lucasU_cassini params (t - 1)
    have e2 : t - 1 + 2 = t + 1 := by omega
    rw [e1, e2, hq, one_pow] at hcass_t
    have hρt : (m : ℤ) ∣ lucasU params (t + t) := by
      rw [← ht]
      exact hρzero
    have hπt : (m : ℤ) ∣ lucasU params (t + t + 1) - 1 := by
      have h := ((lucasUPeriod_dvd_iff params m (lucasUPeriod params m)).mp dvd_rfl).2
      rw [hπρ, ht] at h
      exact h
    have d0 : (m : ℤ) ∣ lucasU params t *
        (lucasU params (t + 1) - lucasU params (t - 1)) := by
      have heq : lucasU params t * (lucasU params (t + 1) - lucasU params (t - 1)) =
          lucasU params (t + t) := by
        linear_combination -hadd_even
      rw [heq]
      exact hρt
    have d1 : (m : ℤ) ∣ lucasU params (t + 1) * lucasU params (t + 1) -
        lucasU params t * lucasU params t - 1 := by
      obtain ⟨k, hk⟩ := hπt
      exact ⟨k, by linear_combination hk - hadd_odd⟩
    have e : lucasU params t * lucasU params t -
        lucasU params (t - 1) * lucasU params (t + 1) = 1 := by
      linear_combination hcass_t
    have d2 : (m : ℤ) ∣ lucasU params (t + 1) *
        (lucasU params (t + 1) - lucasU params (t - 1)) - 2 := by
      obtain ⟨k1, hk1⟩ := d1
      exact ⟨k1, by linear_combination hk1 + e⟩
    have hℓodd : Odd ℓ := hℓ.odd_of_ne_two hℓ2
    have hmodd : Odd m := by
      rw [hmℓ]
      exact hℓodd.pow
    obtain ⟨j, hj⟩ := hmodd
    have hj' : (m : ℤ) = 2 * (j : ℤ) + 1 := by exact_mod_cast hj
    have hcop_t : IsCoprime (lucasU params (t + 1) - lucasU params (t - 1)) (m : ℤ) := by
      obtain ⟨k2, hk2⟩ := d2
      refine ⟨-((j : ℤ) * lucasU params (t + 1)), 1 + (j : ℤ) * k2, ?_⟩
      linear_combination (-(j : ℤ)) * hk2 + hj'
    have hBt : (m : ℤ) ∣ lucasU params t :=
      (isCoprime_comm.mp hcop_t).dvd_of_dvd_mul_right d0
    have hAcop : IsCoprime (lucasU params (t + 1)) (m : ℤ) := by
      obtain ⟨k1, hk1⟩ := d1
      obtain ⟨kb, hkb⟩ := hBt
      have hk3 : lucasU params (t + 1) * lucasU params (t + 1) - 1 =
          (m : ℤ) * (k1 + lucasU params t * kb) := by
        linear_combination hk1 + lucasU params t * hkb
      refine ⟨lucasU params (t + 1), -(k1 + lucasU params t * kb), ?_⟩
      linear_combination hk3
    have hρle := lucasURestrictedPeriod_le_of_return params m t (by omega : 0 < t) hBt hAcop
    omega
  · exact hπρ

end

end MetaMathlibExt
