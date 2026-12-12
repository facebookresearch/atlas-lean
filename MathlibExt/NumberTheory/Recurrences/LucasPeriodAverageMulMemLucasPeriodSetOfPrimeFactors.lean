/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverage
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Multiplying period-set members by numbers with no new prime factors

This module proves that multiplying a member `n` of the Lucas period set `S(U)` by a
positive integer `m` whose prime divisors all divide `n` stays in `S(U)`, and that the
product lies in the average set `S'(U)` with integral averages when `n` is coprime to
`P - Q - 1` (if nonzero) or to `Q - 1` (if `P - Q - 1 = 0`). A period-set member lifts
along any of its divisors, and the lift iterates along the prime factors of `m`.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Corollary 2.3.
-/

namespace MetaMathlibExt

@[expose] public section

/- The one-step defect of periodicity is a multiple of the modulus by a recurrence. -/
private theorem deform_exists_of_mem_lucasPeriodSet (params : LucasSequenceParams) (m : ℕ)
    (hm : m ∈ lucasPeriodSet params) (w : ℕ → ℤ)
    (hw : ∀ j, w (j + 2) = params.p * w (j + 1) - params.q * w j) :
    ∃ v : ℕ → ℤ, (∀ j, w (j + m) = w j + (m : ℤ) * v j) ∧
      (∀ j, v (j + 2) = params.p * v (j + 1) - params.q * v j) := by
  have hm0 : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm.1.ne'
  have shift : ∀ j, w (j + m) ≡ w j [ZMOD m] := by
    have h := (lucasUPeriod_isPeriod_of_secondOrder params m hm.1 hm.2.1 w hw).2.2.1
    have hp : Function.Periodic (fun j => (w j : ZMod m)) (lucasUPeriod params m) := by
      intro j
      exact (ZMod.intCast_eq_intCast_iff _ _ m).mpr (h j)
    obtain ⟨t, ht⟩ := hm.2.2
    intro j
    apply (ZMod.intCast_eq_intCast_iff _ _ m).mp
    have hh := hp.nat_mul t j
    simp only [Nat.cast_id] at hh
    rw [Nat.mul_comm, ← ht] at hh
    exact hh
  have hd (j : ℕ) : (m : ℤ) ∣ w (j + m) - w j :=
    dvd_sub_comm.mp
      (Int.modEq_iff_dvd.mp (shift j))
  choose v hv using hd
  have heq (j : ℕ) : w (j + m) = w j + (m : ℤ) * v j := by
    linear_combination hv j
  refine ⟨v, heq, fun j => ?_⟩
  apply mul_left_cancel₀ hm0
  have h₀ := heq j
  have h₁ := heq (j + 1)
  have h₂ := heq (j + 2)
  have hw' := hw (j + m)
  rw [Nat.add_right_comm j 2 m] at h₂
  rw [Nat.add_right_comm j 1 m] at h₁
  linear_combination hw' - hw j - h₂ + params.p * h₁ - params.q * h₀

/- The defect accumulates linearly over blocks, modulo the lifted modulus. -/
private theorem deform_congr_of_mem_lucasPeriodSet (params : LucasSequenceParams) (m k : ℕ)
    (hm : m ∈ lucasPeriodSet params) (hkm : k ∣ m) (w v : ℕ → ℤ)
    (heq : ∀ j, w (j + m) = w j + (m : ℤ) * v j)
    (hvrec : ∀ j, v (j + 2) = params.p * v (j + 1) - params.q * v j) :
    ∀ t j, w (j + m * t) ≡ w j + (m : ℤ) * t * v j [ZMOD m * k] := by
  have hdiv : (m * k : ℤ) ∣ (m : ℤ) * m :=
    mul_dvd_mul_left (m : ℤ) (Int.natCast_dvd_natCast.mpr hkm)
  have shift : ∀ j, v (j + m) ≡ v j [ZMOD m] := by
    have h := (lucasUPeriod_isPeriod_of_secondOrder params m hm.1 hm.2.1 v hvrec).2.2.1
    have hp : Function.Periodic (fun j => (v j : ZMod m)) (lucasUPeriod params m) := by
      intro j
      exact (ZMod.intCast_eq_intCast_iff _ _ m).mpr (h j)
    obtain ⟨t, ht⟩ := hm.2.2
    intro j
    apply (ZMod.intCast_eq_intCast_iff _ _ m).mp
    have hh := hp.nat_mul t j
    simp only [Nat.cast_id] at hh
    rw [Nat.mul_comm, ← ht] at hh
    exact hh
  have hvper (t j : ℕ) : v (j + m * t) ≡ v j [ZMOD m] := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact (shift _).trans ih
  intro t j
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, heq]
    have hscale := ((hvper t j).mul_left' (c := (m : ℤ))).of_dvd hdiv
    have h := ih.add hscale
    simpa only [Nat.cast_succ] using h.trans (by
      apply Int.modEq_iff_dvd.mpr
      refine ⟨0, ?_⟩
      ring)

/- A period-set member lifts along any of its divisors. -/
private theorem lift_mem_lucasPeriodSet_of_dvd (params : LucasSequenceParams) (m k : ℕ)
    (hm : m ∈ lucasPeriodSet params) (hk : 0 < k) (hkm : k ∣ m) :
    m * k ∈ lucasPeriodSet params := by
  obtain ⟨v, heq, hvrec⟩ :=
    deform_exists_of_mem_lucasPeriodSet params m hm (lucasU params) (lucasU_add_two params)
  have hper : ∀ j, lucasU params (j + m * k) ≡ lucasU params j [ZMOD m * k] := by
    intro j
    have hz : lucasU params j + (m : ℤ) * k * v j ≡ lucasU params j [ZMOD m * k] := by
      apply Int.modEq_iff_dvd.mpr
      refine ⟨-v j, ?_⟩
      ring
    exact (deform_congr_of_mem_lucasPeriodSet params m k hm hkm _ v heq hvrec k j).trans hz
  refine ⟨Nat.mul_pos hm.1 hk, ?_, ?_⟩
  · rw [Nat.cast_mul]
    exact hm.2.1.mul_left (hm.2.1.of_isCoprime_of_dvd_left
      (Int.natCast_dvd_natCast.mpr hkm))
  · apply (lucasUPeriod_dvd_iff params (m * k) (m * k)).mpr
    constructor
    · simpa only [Nat.zero_add, lucasU, Nat.cast_mul] using
        Int.modEq_zero_iff_dvd.mp (hper 0)
    · simpa only [Nat.add_comm 1, lucasU, Nat.cast_mul, sub_zero] using
        dvd_sub_comm.mp (Int.modEq_iff_dvd.mp (hper 1))

/- Integral averages lift along a divisor of a period-set member. -/
private theorem lift_sum_of_mem_lucasPeriodSet_of_dvd (params : LucasSequenceParams) (m k : ℕ)
    (hm : m ∈ lucasPeriodSet params) (ha : lucasAllAveragesIntegral params m)
    (hkm : k ∣ m) (w : ℕ → ℤ)
    (hw : ∀ j, w (j + 2) = params.p * w (j + 1) - params.q * w j) :
    ((m * k : ℕ) : ℤ) ∣ ∑ i ∈ Finset.Icc 1 (m * k), w i := by
  have hdiv : (m * k : ℤ) ∣ (m : ℤ) * m :=
    mul_dvd_mul_left (m : ℤ) (Int.natCast_dvd_natCast.mpr hkm)
  obtain ⟨v, heq, hvrec⟩ := deform_exists_of_mem_lucasPeriodSet params m hm w hw
  have hval := deform_congr_of_mem_lucasPeriodSet params m k hm hkm w v heq hvrec
  have hblock (t : ℕ) :
      (∑ i ∈ Finset.range m, w (m * t + (i + 1))) ≡
        ∑ i ∈ Finset.range m, w (i + 1) [ZMOD m * k] := by
    have hs := Int.ModEq.sum (s := Finset.range m) (fun i _ => hval t (i + 1))
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    have hvsum : (m : ℤ) ∣ ∑ i ∈ Finset.range m, v (i + 1) := by
      simpa only [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
        Nat.add_sub_cancel, Nat.add_comm 1] using ha v hvrec
    have hc : (m * k : ℤ) ∣ (m : ℤ) * t * ∑ i ∈ Finset.range m, v (i + 1) := by
      exact hdiv.trans (by
        obtain ⟨a, ha⟩ := hvsum
        refine ⟨(t : ℤ) * a, ?_⟩
        rw [ha]
        ring)
    have hz := Int.modEq_zero_iff_dvd.mpr hc
    simpa [Finset.sum_add_distrib, ← Finset.mul_sum, Nat.add_comm] using hs.trans
      ((Int.ModEq.refl (∑ i ∈ Finset.range m, w (i + 1))).add hz)
  have hsum (t : ℕ) :
      (∑ i ∈ Finset.range (m * t), w (i + 1)) ≡
        (t : ℤ) * ∑ i ∈ Finset.range m, w (i + 1) [ZMOD m * k] := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, Nat.cast_succ, add_mul, one_mul]
      exact ih.add (hblock t)
  have hs : (m : ℤ) ∣ ∑ i ∈ Finset.range m, w (i + 1) := by
    simpa only [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
      Nat.add_sub_cancel, Nat.add_comm 1] using ha w hw
  have hd : (m * k : ℤ) ∣ (k : ℤ) * ∑ i ∈ Finset.range m, w (i + 1) := by
    simpa only [mul_comm (k : ℤ) (m : ℤ)] using mul_dvd_mul_left (k : ℤ) hs
  have hh := (hsum k).trans (Int.modEq_zero_iff_dvd.mpr hd)
  have hz := Int.modEq_zero_iff_dvd.mp hh
  simpa only [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel, Nat.add_comm 1, Nat.cast_mul] using hz

/- Period membership and integral averages both lift along a divisor. -/
private theorem lift_full_of_mem_lucasPeriodSet_of_dvd (params : LucasSequenceParams)
    (m k : ℕ) (hm : m ∈ lucasPeriodSet params)
    (ha : lucasAllAveragesIntegral params m) (hk : 0 < k) (hkm : k ∣ m) :
    m * k ∈ lucasPeriodSet params ∧ lucasAllAveragesIntegral params (m * k) :=
  ⟨lift_mem_lucasPeriodSet_of_dvd params m k hm hk hkm,
    fun w hw => lift_sum_of_mem_lucasPeriodSet_of_dvd params m k hm ha hkm w hw⟩

/- Coprimality with the sum-formula factor gives integral averages. -/
private theorem averages_integral_of_coprime (params : LucasSequenceParams) (n : ℕ)
    (hn : n ∈ lucasPeriodSet params)
    (hcase : (params.p - params.q - 1 ≠ 0 ∧ IsCoprime (params.p - params.q - 1) (n : ℤ)) ∨
      (params.p - params.q - 1 = 0 ∧ IsCoprime (params.q - 1) (n : ℤ))) :
    lucasAllAveragesIntegral params n := by
  obtain ⟨hret0, hret1⟩ := (lucasUPeriod_dvd_iff params n n).mp hn.2.2
  have hsum : (n : ℤ) ∣ ∑ i ∈ Finset.Icc 1 n, lucasU params i := by
    rcases hcase with ⟨hab, hcop⟩ | ⟨hab, hcop⟩
    · have hform := (lucasU_sum_formula params n).1 hab
      have hdvd : (n : ℤ) ∣ (params.p - params.q - 1) *
          ∑ i ∈ Finset.Icc 1 n, lucasU params i := by
        rw [hform]
        exact dvd_sub hret1 (dvd_mul_of_dvd_right hret0 _)
      exact hcop.symm.dvd_of_dvd_mul_left hdvd
    · have hform := (lucasU_sum_formula params n).2 hab
      have hdvd : (n : ℤ) ∣ (params.q - 1) *
          ∑ i ∈ Finset.Icc 1 n, lucasU params i := by
        rw [hform]
        exact dvd_sub hret1 (dvd_refl _)
      exact hcop.symm.dvd_of_dvd_mul_left hdvd
  exact (lcm_mem_lucasAverageSet params n n n ⟨hn, hsum⟩ ⟨hn, hsum⟩ dvd_rfl).2.2.1

/- The lift iterates along the prime factors of the multiplier. -/
private theorem mul_mem_of_primeFactors_aux (params : LucasSequenceParams) (n : ℕ)
    (hn : n ∈ lucasPeriodSet params) (m : ℕ) (hm : 0 < m)
    (hmn : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ m → ℓ ∣ n) :
    m * n ∈ lucasPeriodSet params ∧
      (lucasAllAveragesIntegral params n → lucasAllAveragesIntegral params (m * n)) := by
  revert hm hmn
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hmn
    by_cases hm1 : m = 1
    · subst hm1
      simp only [one_mul]
      exact ⟨hn, fun h => h⟩
    · obtain ⟨p, hpprime, hpdvd⟩ := Nat.exists_prime_and_dvd hm1
      have hpn : p ∣ n := hmn p hpprime hpdvd
      have hppos : 0 < p := hpprime.pos
      have hplt : 1 < p := hpprime.one_lt
      have hdiv : p * (m / p) = m := Nat.mul_div_cancel' hpdvd
      have hle : p ≤ m := Nat.le_of_dvd hm hpdvd
      have hqpos : 0 < m / p := Nat.div_pos hle hppos
      have hqlt : m / p < m := Nat.div_lt_self hm hplt
      have hqdvd : m / p ∣ m := ⟨p, by rw [mul_comm]; exact hdiv.symm⟩
      have hqmn : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ m / p → ℓ ∣ n :=
        fun ℓ hℓ h => hmn ℓ hℓ (h.trans hqdvd)
      obtain ⟨hmem, havg⟩ := ih (m / p) hqlt hqpos hqmn
      have hpmem : p ∣ m / p * n := hpn.trans (dvd_mul_left n (m / p))
      have heq : m * n = p * (m / p * n) := by
        conv_lhs => rw [← hdiv]
        rw [Nat.mul_assoc]
      rw [heq]
      refine ⟨?_, fun havg_n => ?_⟩
      · have h := lift_mem_lucasPeriodSet_of_dvd params (m / p * n) p hmem hppos hpmem
        rwa [mul_comm (m / p * n) p] at h
      · have havg' := havg havg_n
        have h := (lift_full_of_mem_lucasPeriodSet_of_dvd params (m / p * n) p hmem
          havg' hppos hpmem).2
        rwa [mul_comm (m / p * n) p] at h

/-- **Multiplying a member of $S(U)$ by a number with no new prime factors.** Let $P, Q$ be
integers with $Q \ne 0$, let $U = U(P, Q)$ be their Lucas sequence, write $a = P$ and $b = -Q$, and
let $S(U)$ be the set of positive integers $n$ coprime to $Q$ whose period $\pi_U(n)$ modulo $n$
divides $n$. Let $m > 0$ and $n \in S(U)$ be such that every prime divisor of $m$ divides $n$.
Then $m n \in S(U)$. If moreover $a + b - 1 \ne 0$ and $\gcd(a + b - 1, n) = 1$, or $a + b - 1 = 0$
and $\gcd(-b - 1, n) = 1$, then $m n$ lies in $S'(U)$, the set of $t \in S(U)$ with
$t \mid U_1 + \dots + U_t$, and $m n$ divides $w_1 + \dots + w_{mn}$ for every integer sequence
$w$ with $w_{k+2} = a w_{k+1} + b w_k$ for all $k \ge 0$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Corollary 2.3
(`integers-2024-A36-cor-2-3`). -/
public theorem mul_mem_lucasPeriodSet_of_primeFactors (params : LucasSequenceParams)
    (m n : ℕ) (hm : 0 < m) (hn : n ∈ lucasPeriodSet params)
    (hmn : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ m → ℓ ∣ n) :
    m * n ∈ lucasPeriodSet params ∧
    ((params.p - params.q - 1 ≠ 0 ∧ IsCoprime (params.p - params.q - 1) (n : ℤ)) ∨
        (params.p - params.q - 1 = 0 ∧ IsCoprime (params.q - 1) (n : ℤ)) →
      m * n ∈ lucasAverageSet params ∧ lucasAllAveragesIntegral params (m * n))
    := by
  obtain ⟨hmem, havg⟩ := mul_mem_of_primeFactors_aux params n hn m hm hmn
  refine ⟨hmem, fun hcase => ?_⟩
  have havg_n := averages_integral_of_coprime params n hn hcase
  have havg_mn := havg havg_n
  exact ⟨⟨hmem, havg_mn _ (lucasU_add_two params)⟩, havg_mn⟩

end

end MetaMathlibExt
