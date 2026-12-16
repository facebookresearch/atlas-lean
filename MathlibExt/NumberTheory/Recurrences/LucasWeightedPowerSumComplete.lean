/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import MathlibExt.NumberTheory.Recurrences.LucasAdditionCompanion
public import MathlibExt.NumberTheory.Recurrences.LucasBinomialSum
public import MathlibExt.NumberTheory.Recurrences.LucasCompanionIdentity
public import MathlibExt.NumberTheory.Recurrences.LucasCompanionSquare
public import MathlibExt.NumberTheory.Recurrences.LucasRatioLowerBound
public import MathlibExt.NumberTheory.Recurrences.LucasRootPower
public import MathlibExt.NumberTheory.Recurrences.LucasWeightedPowerSumAlphaBounds
public import MathlibExt.NumberTheory.Recurrences.LucasWeightedPowerSumExistsRemaindersWeightedPowerSum
public import MathlibExt.NumberTheory.Recurrences.LucasWeightedPowerSumLogBoundsNeg
public import MathlibExt.NumberTheory.Recurrences.LucasWeightedPowerSumLogBoundsPos
public import MathlibExt.NumberTheory.Recurrences.LucasWeightedPowerSumParameterBound
public import MathlibExt.NumberTheory.Recurrences.LucasWeightedPowerSumLucasVQuadraticEqPmDiscrZpow
public import MathlibExt.NumberTheory.Recurrences.LucasWeightedPowerSumRemainderPos
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.Recurrences.LucasBinetFormula
import MathlibExt.NumberTheory.Recurrences.LucasDoublingDivisibility
import MathlibExt.NumberTheory.Recurrences.LucasParityDivisibility
import MathlibExt.NumberTheory.Recurrences.LucasSequenceAddition

/-!
# The equation `Σ_{j=1}^k j U_j^p = U_n^q` for Lucas sequences

This module proves the remaining three theorems from Earp-Lynch, Earp-Lynch, Kihel and Pongsumpun
(The Fibonacci Quarterly 62 (2024), no. 3):

1. `padicValInt_lucasU_of_dvd_discr` (Lemma 2.6): valuation of $U_n$ at a prime dividing $D$.
2. `lucasV_quadratic_eq_pm_discr_zpow` (Lemma 2.7): solutions of
   $V_p k^2 + (V_p - 2) k - 1 = \pm D^{p-q} V_p^2$.
3. `one_add_two_mul_pow_eq_lucasU_pow_iff` (Theorem 1.1 / Proposition 3.1): solutions of
   $1 + 2 x^p = U_n^q$ for $y = \pm 1$.
4. `weighted_power_sum_ne_lucasU_pow` (Theorem 1.1, second part): no solutions of
   $\sum_{j=1}^k j U_j^p = U_n^q$ for $k \ge 3$ and $p, q \le 11$.
-/

namespace MetaMathlibExt

@[expose] public section

/-! ### Section 1: `padicValInt_lucasU_of_dvd_discr` -/

private theorem int_prime_of_nat {ℓ : ℕ} (hℓ : ℓ.Prime) : Prime (ℓ : ℤ) :=
  Nat.prime_iff_prime_int.mp hℓ

private theorem lucasU_pos_of_params (P : LucasSequenceParams) (hx : 1 ≤ P.p)
    (hy : |P.q + 1| ≤ P.p) {n : ℕ} (hn : 1 ≤ n) : 0 < lucasU P n := by
  have hDnn : 0 ≤ P.p ^ 2 - 4 * P.q := by
    by_cases hq : P.q ≤ 0
    · nlinarith
    · have hle : P.q + 1 ≤ P.p := (abs_le.mp hy).2
      nlinarith
  rcases hDnn.eq_or_lt with hD0 | hDpos
  · have hqpos : 0 < P.q := by
      by_contra! hq
      have : 0 < P.p ^ 2 - 4 * P.q := by nlinarith
      omega
    have hle : P.q + 1 ≤ P.p := (abs_le.mp hy).2
    have hq1 : P.q = 1 := by nlinarith
    have hp2 : P.p = 2 := by nlinarith
    have hU : ∀ m : ℕ, lucasU P m = (m : ℤ) := by
      intro m
      induction m using Nat.twoStepInduction with
      | zero => simp [lucasU]
      | one => simp [lucasU]
      | more m ih0 ih1 =>
        rw [lucasU_add_two, ih0, ih1, hp2, hq1]
        push_cast
        ring
    rw [hU n]
    exact_mod_cast hn
  · by_cases hn1 : n = 1
    · subst hn1; simp [lucasU]
    · have hb := (lucasU_lucasV_alpha_bounds P hx hy hDpos (by omega : 2 ≤ n)).1
      have hαpos : 0 < ((P.p : ℝ) + Real.sqrt ((P.p : ℝ) ^ 2 - 4 * P.q)) / 2 := by
        have hp' : (0 : ℝ) < P.p := by exact_mod_cast (show 0 < P.p by omega)
        have hs' : 0 ≤ Real.sqrt ((P.p : ℝ) ^ 2 - 4 * P.q) := Real.sqrt_nonneg _
        linarith
      have hposR : (0 : ℝ) < lucasU P n := by
        have hp' : (0 : ℝ) < P.p := by exact_mod_cast (show 0 < P.p by omega)
        exact lt_of_lt_of_le (mul_pos hp' (pow_pos hαpos _)) hb
      exact_mod_cast hposR

private def lucasSubParams (P : LucasSequenceParams) (m : ℕ) : LucasSequenceParams where
  p := lucasV P m
  q := P.q ^ m
  q_ne_zero := pow_ne_zero m P.q_ne_zero

private theorem lucasU_mul_eq (P : LucasSequenceParams) (m k : ℕ) :
    lucasU P (m * k) = lucasU P m * lucasU (lucasSubParams P m) k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [lucasU]
  | one => simp [lucasU]
  | more k ih0 ih1 =>
    have hm : m ≤ m * (k + 1) := by rw [Nat.mul_succ]; omega
    have hsub : m * (k + 1) - m = m * k := by simp [Nat.mul_succ]
    rw [show m * (k + 2) = m * (k + 1) + m by rw [Nat.mul_succ],
      lucasU_add_eq_mul_lucasV_sub P hm, hsub, ih1, ih0, lucasU_add_two]
    dsimp [lucasSubParams]
    ring

private def discrBinomA (p D : ℤ) (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k / 2 + 1), (k.choose (2 * j) : ℤ) * p ^ (k - 2 * j) * D ^ j

private def discrBinomB (p D : ℤ) (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range ((k + 1) / 2), (k.choose (2 * j + 1) : ℤ) * p ^ (k - 1 - 2 * j) * D ^ j

private theorem discrBinom_step (p D : ℤ) (k : ℕ) :
    discrBinomA p D (k + 1) = p * discrBinomA p D k + D * discrBinomB p D k ∧
    discrBinomB p D (k + 1) = discrBinomA p D k + p * discrBinomB p D k := by
  have hA (m : ℕ) (hm : m ≤ k + 1) : discrBinomA p D m =
      ∑ j ∈ Finset.range (k + 2), (m.choose (2 * j) : ℤ) * p ^ (m - 2 * j) * D ^ j := by
    unfold discrBinomA
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
    rw [Finset.mem_range] at hj
    simp [Nat.choose_eq_zero_of_lt (by omega : m < 2 * j)]
  have hB (m : ℕ) (hm : m ≤ k + 1) : discrBinomB p D m =
      ∑ j ∈ Finset.range (k + 2), (m.choose (2 * j + 1) : ℤ) * p ^ (m - 1 - 2 * j) * D ^ j := by
    unfold discrBinomB
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
    rw [Finset.mem_range] at hj
    simp [Nat.choose_eq_zero_of_lt (by omega : m < 2 * j + 1)]
  constructor
  · rw [hA (k + 1) le_rfl, hA k (by omega), hB k (by omega)]
    rw [Finset.sum_range_succ' _ (k + 1), Finset.sum_range_succ' _ (k + 1)]
    have hlast :
        (k.choose (2 * (k + 1) + 1) : ℤ) * p ^ (k - 1 - 2 * (k + 1)) * D ^ (k + 1) = 0 := by
      simp [Nat.choose_eq_zero_of_lt (by omega : k < 2 * (k + 1) + 1)]
    rw [Finset.sum_range_succ _ (k + 1), hlast, add_zero]
    simp only [Nat.mul_zero, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, pow_zero, mul_one,
      one_mul]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← pow_succ']
    have hsum :
        ∑ j ∈ Finset.range (k + 1),
            ((k + 1).choose (2 * (j + 1)) : ℤ) * p ^ (k + 1 - 2 * (j + 1)) * D ^ (j + 1) =
          (∑ j ∈ Finset.range (k + 1),
              p * ((k.choose (2 * (j + 1)) : ℤ) * p ^ (k - 2 * (j + 1)) * D ^ (j + 1))) +
            ∑ j ∈ Finset.range (k + 1),
              D * ((k.choose (2 * j + 1) : ℤ) * p ^ (k - 1 - 2 * j) * D ^ j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, Nat.choose_succ_succ, Nat.cast_add]
      by_cases h : k < 2 * j + 1
      · simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : k < 2 * j + 2)]
      · by_cases h2 : k < 2 * j + 2
        · have hk : k = 2 * j + 1 := by omega
          simp [hk, pow_succ]
          ring
        · rw [show k + 1 - (2 * j + 1 + 1) = k - (2 * j + 2) + 1 by omega,
            show k - 1 - 2 * j = k - (2 * j + 2) + 1 by omega,
            show k - (2 * j + 1 + 1) = k - (2 * j + 2) by omega,
            pow_succ p, pow_succ D]
          ring
    linarith [hsum]
  · rw [hB (k + 1) le_rfl, hA k (by omega), hB k (by omega), Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.choose_succ_succ, Nat.cast_add]
    by_cases h : k < 2 * j
    · simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : k < 2 * j + 1)]
    · by_cases h1 : k < 2 * j + 1
      · have hk : k = 2 * j := by omega
        simp [hk]
      · rw [show k + 1 - 1 - 2 * j = k - 2 * j by omega,
          show k - 2 * j = (k - 1 - 2 * j) + 1 by omega, pow_succ p]
        ring

private theorem two_pow_mul_lucasU_eq_discrBinomB (Q : LucasSequenceParams) {k : ℕ} (hk : 1 ≤ k) :
    2 ^ (k - 1) * lucasU Q k = discrBinomB Q.p (Q.p ^ 2 - 4 * Q.q) k := by
  let D := Q.p ^ 2 - 4 * Q.q
  have hBrec (m : ℕ) : discrBinomB Q.p D (m + 2) =
      2 * Q.p * discrBinomB Q.p D (m + 1) - 4 * Q.q * discrBinomB Q.p D m := by
    have h1 := discrBinom_step Q.p D m
    have h2 := discrBinom_step Q.p D (m + 1)
    dsimp [D] at h1 h2 ⊢
    linear_combination h2.2 + h1.1 - Q.p * h1.2
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  clear hk
  simp only [Nat.succ_eq_add_one]
  induction m using Nat.twoStepInduction with
  | zero => simp [lucasU, discrBinomB]
  | one => simp [lucasU, discrBinomB]
  | more m ih0 ih1 =>
    rw [show m + 2 + 1 - 1 = m + 2 by omega, show m + 2 + 1 = (m + 1) + 2 by omega, lucasU_add_two]
    change (2 : ℤ) ^ (m + 2) * (Q.p * lucasU Q (m + 2) - Q.q * lucasU Q (m + 1)) =
      discrBinomB Q.p D ((m + 1) + 2)
    rw [hBrec (m + 1)]
    simp only [Nat.add_sub_cancel] at ih0 ih1
    rw [← ih0, ← ih1]
    have h1 : (2 : ℤ) ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [pow_succ']
    have h2 : (2 : ℤ) ^ (m + 2) = 4 * 2 ^ m := by rw [pow_succ', pow_succ']; ring
    linear_combination Q.p * lucasU Q (m + 2) * h1 - Q.q * lucasU Q (m + 1) * h2

private theorem lucasU_modEq_of_dvd_discr (Q : LucasSequenceParams) {ℓ : ℕ}
    (hℓD : (ℓ : ℤ) ∣ Q.p ^ 2 - 4 * Q.q) {k : ℕ} (hk : 1 ≤ k) :
    2 ^ (k - 1) * lucasU Q k ≡ (k : ℤ) * Q.p ^ (k - 1) [ZMOD ℓ] := by
  rw [two_pow_mul_lucasU_eq_discrBinomB Q hk, discrBinomB]
  have hpos : 0 < (k + 1) / 2 := by omega
  rw [show (k + 1) / 2 = ((k + 1) / 2 - 1) + 1 by omega, Finset.sum_range_succ']
  simp only [Nat.mul_zero, zero_add, Nat.choose_one_right, Nat.sub_zero, pow_zero, mul_one]
  have htail : ∑ j ∈ Finset.range ((k + 1) / 2 - 1),
      (k.choose (2 * (j + 1) + 1) : ℤ) * Q.p ^ (k - 1 - 2 * (j + 1)) *
        (Q.p ^ 2 - 4 * Q.q) ^ (j + 1) ≡ 0 [ZMOD ℓ] := by
    rw [Int.modEq_zero_iff_dvd]
    refine Finset.dvd_sum fun j _ => ?_
    exact dvd_mul_of_dvd_right (dvd_pow hℓD (Nat.succ_ne_zero j)) _
  simpa only [zero_add] using htail.add_right ((k : ℤ) * Q.p ^ (k - 1))

/-- For the Lucas sequence $U(P,Q)$ with integer parameters and $Q \ne 0$, let $\ell$ be a prime
divisor of $D = P^2 - 4Q$. If $\ell \ge 5$ or $\ell^2 \mid D$, then
$2^{\ell-1} U_\ell \equiv \ell P^{\ell-1} \pmod{\ell^2}$.

Source: derived here from the binomial expansion in the discriminant. -/
public theorem two_pow_mul_lucasU_prime_modEq_sq (Q : LucasSequenceParams) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hℓD : (ℓ : ℤ) ∣ Q.p ^ 2 - 4 * Q.q)
    (hcond : 5 ≤ ℓ ∨ (ℓ : ℤ) ^ 2 ∣ Q.p ^ 2 - 4 * Q.q) :
    2 ^ (ℓ - 1) * lucasU Q ℓ ≡ (ℓ : ℤ) * Q.p ^ (ℓ - 1) [ZMOD (ℓ : ℤ) ^ 2] := by
  have hℓ1 : 1 ≤ ℓ := hℓ.one_le
  rw [two_pow_mul_lucasU_eq_discrBinomB Q hℓ1, discrBinomB]
  have hpos : 0 < (ℓ + 1) / 2 := by omega
  rw [show (ℓ + 1) / 2 = ((ℓ + 1) / 2 - 1) + 1 by omega, Finset.sum_range_succ']
  simp only [Nat.mul_zero, zero_add, Nat.choose_one_right, Nat.sub_zero, pow_zero, mul_one]
  have htail : ∑ j ∈ Finset.range ((ℓ + 1) / 2 - 1),
      (ℓ.choose (2 * (j + 1) + 1) : ℤ) * Q.p ^ (ℓ - 1 - 2 * (j + 1)) *
        (Q.p ^ 2 - 4 * Q.q) ^ (j + 1) ≡ 0 [ZMOD (ℓ : ℤ) ^ 2] := by
    rw [Int.modEq_zero_iff_dvd]
    refine Finset.dvd_sum fun j hj => ?_
    rw [Finset.mem_range] at hj
    by_cases hlt : 2 * (j + 1) + 1 < ℓ
    · have hch : (ℓ : ℤ) ∣ (ℓ.choose (2 * (j + 1) + 1) : ℤ) := by
        exact_mod_cast hℓ.dvd_choose_self (by omega) hlt
      have hD : (ℓ : ℤ) ∣ (Q.p ^ 2 - 4 * Q.q) ^ (j + 1) := dvd_pow hℓD (Nat.succ_ne_zero j)
      rw [sq, mul_assoc]
      exact mul_dvd_mul hch (dvd_mul_of_dvd_right hD _)
    · have heq : 2 * (j + 1) + 1 = ℓ := by omega
      have hD2 : (ℓ : ℤ) ^ 2 ∣ (Q.p ^ 2 - 4 * Q.q) ^ (j + 1) := by
        rcases hcond with h5 | hsq
        · have hj2 : 2 ≤ j + 1 := by omega
          exact (pow_dvd_pow_of_dvd hℓD 2).trans (pow_dvd_pow _ hj2)
        · exact hsq.trans (dvd_pow_self _ (Nat.succ_ne_zero j))
      exact dvd_mul_of_dvd_right hD2 _
  simpa only [zero_add] using htail.add_right ((ℓ : ℤ) * Q.p ^ (ℓ - 1))

private theorem padicValInt_eq_one_of_dvd_not_sq {ℓ : ℕ} (hℓ : ℓ.Prime) {z : ℤ}
    (hz : z ≠ 0) (hd1 : (ℓ : ℤ) ∣ z) (hd2 : ¬ (ℓ : ℤ) ^ 2 ∣ z) :
    padicValInt ℓ z = 1 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hle : 1 ≤ padicValInt ℓ z := by
    have := (padicValInt_dvd_iff (p := ℓ) 1 z).mp (by simpa using hd1)
    exact this.resolve_left hz
  have hlt : padicValInt ℓ z < 2 := by
    by_contra! hge
    exact hd2 ((padicValInt_dvd_iff (p := ℓ) 2 z).mpr (Or.inr hge))
  omega

private theorem padicValInt_eq_one_of_odd_prime (Q : LucasSequenceParams) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hℓodd : ℓ ≠ 2) (hℓD : (ℓ : ℤ) ∣ Q.p ^ 2 - 4 * Q.q)
    (hℓp : ¬ (ℓ : ℤ) ∣ Q.p) (hU : lucasU Q ℓ ≠ 0)
    (hcond : 5 ≤ ℓ ∨ (ℓ : ℤ) ^ 2 ∣ Q.p ^ 2 - 4 * Q.q) :
    padicValInt ℓ (lucasU Q ℓ) = 1 := by
  have hℓP : Prime (ℓ : ℤ) := int_prime_of_nat hℓ
  have hmod := two_pow_mul_lucasU_prime_modEq_sq Q hℓ hℓD hcond
  have hℓ2 : ¬ (ℓ : ℤ) ∣ 2 := by
    intro h
    have h2 : ℓ ∣ 2 := by exact_mod_cast h
    exact hℓodd ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp h2)
  have hℓpow : ¬ (ℓ : ℤ) ∣ 2 ^ (ℓ - 1) := fun h => hℓ2 (hℓP.dvd_of_dvd_pow h)
  have hℓppow : ¬ (ℓ : ℤ) ∣ Q.p ^ (ℓ - 1) := fun h => hℓp (hℓP.dvd_of_dvd_pow h)
  have hdvd1 : (ℓ : ℤ) ∣ lucasU Q ℓ := by
    have h1 : (ℓ : ℤ) ∣ 2 ^ (ℓ - 1) * lucasU Q ℓ := by
      have h' : (ℓ : ℤ) ∣ 2 ^ (ℓ - 1) * lucasU Q ℓ - (ℓ : ℤ) * Q.p ^ (ℓ - 1) :=
        (dvd_pow_self (ℓ : ℤ) (by norm_num : 2 ≠ 0)).trans hmod.symm.dvd
      have h'' := dvd_add h' (dvd_mul_right (ℓ : ℤ) (Q.p ^ (ℓ - 1)))
      simpa using h''
    exact (hℓP.dvd_or_dvd h1).resolve_left hℓpow
  have hndvd2 : ¬ (ℓ : ℤ) ^ 2 ∣ lucasU Q ℓ := by
    intro h2
    have hmul : (ℓ : ℤ) ^ 2 ∣ 2 ^ (ℓ - 1) * lucasU Q ℓ := dvd_mul_of_dvd_right h2 _
    have h3 : (ℓ : ℤ) ^ 2 ∣ (ℓ : ℤ) * Q.p ^ (ℓ - 1) := by
      have h' := hmod.dvd
      have h'' := dvd_add hmul h'
      simpa using h''
    rw [sq] at h3
    exact hℓppow ((mul_dvd_mul_iff_left (by exact_mod_cast hℓ.ne_zero)).mp h3)
  exact padicValInt_eq_one_of_dvd_not_sq hℓ hU hdvd1 hndvd2

private theorem lucasU_modEq_two_of_even_p (Q : LucasSequenceParams)
    (hp : 2 ∣ Q.p) (hq : ¬ 2 ∣ Q.q) (n : ℕ) :
    lucasU Q n ≡ (n : ℤ) [ZMOD 2] := by
  have hq1 : Q.q ≡ 1 [ZMOD 2] := by
    have : Q.q % 2 = 1 := by omega
    rw [Int.ModEq, this]; rfl
  induction n using Nat.twoStepInduction with
  | zero => simp [lucasU]
  | one => simp [lucasU]
  | more n ih0 ih1 =>
    rw [lucasU_add_two]
    have h1 : Q.p * lucasU Q (n + 1) ≡ 0 [ZMOD 2] :=
      Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hp _)
    have h2 : Q.q * lucasU Q n ≡ 1 * (n : ℤ) [ZMOD 2] := hq1.mul ih0
    have h3 := h1.sub h2
    have h4 : (0 : ℤ) - 1 * (n : ℤ) ≡ (n + 2 : ℕ) [ZMOD 2] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨(n : ℤ) + 1, ?_⟩
      push_cast
      ring
    exact h3.trans h4

private theorem not_dvd_p_and_q_of_odd_prime_dvd_discr (P : LucasSequenceParams)
    (hcop : IsCoprime P.p P.q) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hℓD : (ℓ : ℤ) ∣ P.p ^ 2 - 4 * P.q) : ¬ (ℓ : ℤ) ∣ P.p ∧ ¬ (ℓ : ℤ) ∣ P.q := by
  have hℓP : Prime (ℓ : ℤ) := int_prime_of_nat hℓ
  have hℓp : ¬ (ℓ : ℤ) ∣ P.p := by
    intro hp
    have h4q : (ℓ : ℤ) ∣ 4 * P.q := by
      have := dvd_sub (dvd_pow hp (by norm_num : 2 ≠ 0)) hℓD
      simpa using this
    have hℓq : (ℓ : ℤ) ∣ P.q := by
      rcases hℓP.dvd_or_dvd h4q with h4 | hq
      · have h2 : (ℓ : ℤ) ∣ 2 :=
          hℓP.dvd_of_dvd_pow (show (ℓ : ℤ) ∣ 2 ^ 2 by simpa using h4)
        have : ℓ ∣ 2 := by exact_mod_cast h2
        exact absurd ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp this) hℓ2
      · exact hq
    obtain ⟨a, b, hab⟩ := hcop
    have h1 : (ℓ : ℤ) ∣ 1 := by
      rw [← hab]; exact dvd_add (dvd_mul_of_dvd_right hp a) (dvd_mul_of_dvd_right hℓq b)
    exact hℓ.not_dvd_one (by exact_mod_cast h1)
  have hℓq : ¬ (ℓ : ℤ) ∣ P.q := fun hq =>
    hℓp (hℓP.dvd_of_dvd_pow (by
      have := dvd_add hℓD (dvd_mul_of_dvd_right hq 4); simpa using this))
  exact ⟨hℓp, hℓq⟩

private theorem dvd_two_p_not_q_of_two_dvd_discr (P : LucasSequenceParams)
    (hcop : IsCoprime P.p P.q) (h2D : (2 : ℤ) ∣ P.p ^ 2 - 4 * P.q) :
    (2 : ℤ) ∣ P.p ∧ ¬ (2 : ℤ) ∣ P.q := by
  have h2P : Prime (2 : ℤ) := int_prime_of_nat Nat.prime_two
  have hp2 : (2 : ℤ) ∣ P.p := by
    have h : (2 : ℤ) ∣ P.p ^ 2 := by
      have := dvd_add h2D (dvd_mul_of_dvd_left (by norm_num : (2 : ℤ) ∣ 4) P.q)
      simpa using this
    exact h2P.dvd_of_dvd_pow h
  have hq2 : ¬ (2 : ℤ) ∣ P.q := fun hq => by
    obtain ⟨a, b, hab⟩ := hcop
    have : (2 : ℤ) ∣ 1 := by
      rw [← hab]
      exact dvd_add (dvd_mul_of_dvd_right hp2 a) (dvd_mul_of_dvd_right hq b)
    omega
  exact ⟨hp2, hq2⟩

/-- **Valuation of $U_n$ at a prime dividing the discriminant.** Let $x \ge 1$ and $y \ne 0$ be
coprime integers with $|y + 1| \le x$, let $(U_m)$ be the Lucas sequence with parameters $(x, y)$,
given by $U_0 = 0$, $U_1 = 1$ and $U_{m+2} = x U_{m+1} - y U_m$, and let $\ell$ be a prime
dividing $D = x^2 - 4y$. Write $\nu_\ell$ for the $\ell$-adic valuation of an integer, with
$\nu_\ell(0) = 0$. Then for every $n \ge 1$, $\nu_\ell(U_n) = \nu_\ell(n) + \nu_\ell(U_\ell) - 1$
if $\ell \mid n$, and $\nu_\ell(U_n) = 0$ if $\ell \nmid n$. Moreover, $\nu_\ell(U_\ell) = 1$ if
$\ell \ge 5$.

Coprimality of $x$ and $y$ (Sanna's standing hypothesis) is added to the statement of the paper:
without it, $x = 6$, $y = 3$ and $\ell = 3 \mid D = 24$ give $\nu_3(U_2) = \nu_3(6) = 1 \ne 0$.

Source: Benjamin Earp-Lynch, Simon Earp-Lynch, Omar Kihel and Puntani Pongsumpun, *Extension of the
Equation ∑ j F_j^p = F_n^q to a Family of Lucas Sequences*, The Fibonacci Quarterly 62 (2024),
no. 3, Lemma 2.6 (`fq-2024-earplynch07182024-lem-2.6`). -/
public theorem padicValInt_lucasU_of_dvd_discr (P : LucasSequenceParams) (hx : 1 ≤ P.p)
    (hy : |P.q + 1| ≤ P.p) (hcop : IsCoprime P.p P.q) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓD : (ℓ : ℤ) ∣ P.p ^ 2 - 4 * P.q) {n : ℕ} (hn : 1 ≤ n) :
    (ℓ ∣ n → padicValInt ℓ (lucasU P n) = padicValNat ℓ n + padicValInt ℓ (lucasU P ℓ) - 1) ∧
    (¬ ℓ ∣ n → padicValInt ℓ (lucasU P n) = 0) ∧
    (5 ≤ ℓ → padicValInt ℓ (lucasU P ℓ) = 1) := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓP : Prime (ℓ : ℤ) := int_prime_of_nat hℓ
  have hUne : ∀ m, 1 ≤ m → lucasU P m ≠ 0 := fun m hm => (lucasU_pos_of_params P hx hy hm).ne'
  have hstep_mul (m : ℕ) (hm : 1 ≤ m) (hℓm : ℓ ∣ m) :
      padicValInt ℓ (lucasU P (m * ℓ)) = padicValInt ℓ (lucasU P m) + 1 := by
    have hUm0 : lucasU P m ≠ 0 := hUne m hm
    have hUmℓ0 : lucasU P (m * ℓ) ≠ 0 := hUne (m * ℓ) (Nat.mul_pos hm hℓ.pos)
    by_cases hℓ2 : ℓ = 2
    · subst hℓ2
      obtain ⟨hp2, hq2⟩ := dvd_two_p_not_q_of_two_dvd_discr P hcop hℓD
      have hUm2 : (2 : ℤ) ∣ lucasU P m := by
        have hm2 : (2 : ℤ) ∣ (m : ℤ) := by exact_mod_cast hℓm
        exact Int.modEq_zero_iff_dvd.mp
          ((lucasU_modEq_two_of_even_p P hp2 hq2 m).trans (Int.modEq_zero_iff_dvd.mpr hm2))
      have hVsq := lucasV_sq_eq P m
      have hD4 : (4 : ℤ) ∣ P.p ^ 2 - 4 * P.q := by
        obtain ⟨r, hr⟩ := hp2
        exact ⟨r ^ 2 - P.q, by rw [hr]; ring⟩
      have hDU16 : (16 : ℤ) ∣ (P.p ^ 2 - 4 * P.q) * lucasU P m ^ 2 := by
        obtain ⟨t, ht⟩ := hUm2
        have hU4 : (4 : ℤ) ∣ lucasU P m ^ 2 := ⟨t ^ 2, by rw [ht]; ring⟩
        simpa using mul_dvd_mul hD4 hU4
      have hQm_odd : ¬ (2 : ℤ) ∣ P.q ^ m := fun h => hq2 (hℓP.dvd_of_dvd_pow h)
      have hV2 : (2 : ℤ) ∣ lucasV P m := by
        have h4 : (2 : ℤ) ∣ lucasV P m ^ 2 := by
          rw [hVsq]
          exact dvd_add ((by norm_num : (2 : ℤ) ∣ 16).trans hDU16)
            (dvd_mul_of_dvd_left (by norm_num) _)
        exact hℓP.dvd_of_dvd_pow h4
      have hV4 : ¬ (4 : ℤ) ∣ lucasV P m := by
        intro h4
        obtain ⟨t, ht⟩ := h4
        have h16 : (16 : ℤ) ∣ lucasV P m ^ 2 := ⟨t ^ 2, by rw [ht]; ring⟩
        have h8 : (8 : ℤ) ∣ 4 * P.q ^ m := by
          have : (8 : ℤ) ∣ lucasV P m ^ 2 - (P.p ^ 2 - 4 * P.q) * lucasU P m ^ 2 :=
            dvd_sub ((by norm_num : (8 : ℤ) ∣ 16).trans h16)
              ((by norm_num : (8 : ℤ) ∣ 16).trans hDU16)
          simpa [hVsq] using this
        exact hQm_odd (by omega)
      have hVne : lucasV P m ≠ 0 := fun h => hV4 (by simp [h])
      have hvalV : padicValInt 2 (lucasV P m) = 1 :=
        padicValInt_eq_one_of_dvd_not_sq Nat.prime_two hVne hV2 (by simpa using hV4)
      rw [Nat.mul_comm m 2, (lucasU_two_mul_and_lucasU_dvd P).1 m,
        padicValInt.mul hUm0 hVne, hvalV]
    · obtain ⟨hℓp, hℓq⟩ := not_dvd_p_and_q_of_odd_prime_dvd_discr P hcop hℓ hℓ2 hℓD
      have hℓUℓ : (ℓ : ℤ) ∣ lucasU P ℓ := by
        have hmod := lucasU_modEq_of_dvd_discr P hℓD hℓ.one_le
        have h0 : (ℓ : ℤ) ∣ 2 ^ (ℓ - 1) * lucasU P ℓ :=
          Int.modEq_zero_iff_dvd.mp (hmod.trans (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))
        have hℓ2' : ¬ (ℓ : ℤ) ∣ 2 ^ (ℓ - 1) := fun h => by
          have : ℓ ∣ 2 := by exact_mod_cast hℓP.dvd_of_dvd_pow h
          exact hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp this)
        exact (hℓP.dvd_or_dvd h0).resolve_left hℓ2'
      have hℓUm : (ℓ : ℤ) ∣ lucasU P m :=
        hℓUℓ.trans ((lucasU_two_mul_and_lucasU_dvd P).2.2 ℓ m hℓm)
      have hDm : (lucasSubParams P m).p ^ 2 - 4 * (lucasSubParams P m).q =
          (P.p ^ 2 - 4 * P.q) * lucasU P m ^ 2 := by
        dsimp [lucasSubParams]; linarith [lucasV_sq_eq P m]
      have hℓ2Dm : (ℓ : ℤ) ^ 2 ∣ (lucasSubParams P m).p ^ 2 - 4 * (lucasSubParams P m).q := by
        rw [hDm]; exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hℓUm 2) _
      have hℓDm : (ℓ : ℤ) ∣ (lucasSubParams P m).p ^ 2 - 4 * (lucasSubParams P m).q :=
        (dvd_pow_self (ℓ : ℤ) (by norm_num : 2 ≠ 0)).trans hℓ2Dm
      have hℓVm : ¬ (ℓ : ℤ) ∣ (lucasSubParams P m).p := by
        intro hV
        have h4qm : (ℓ : ℤ) ∣ 4 * P.q ^ m := by
          have : (lucasSubParams P m).p ^ 2 - (P.p ^ 2 - 4 * P.q) * lucasU P m ^ 2 =
              4 * P.q ^ m := by
            dsimp [lucasSubParams]; linarith [lucasV_sq_eq P m]
          rw [← this]
          exact dvd_sub (dvd_pow hV (by norm_num : 2 ≠ 0)) (dvd_mul_of_dvd_left hℓD _)
        rcases hℓP.dvd_or_dvd h4qm with h4 | hqm
        · have h2 : (ℓ : ℤ) ∣ 2 :=
            hℓP.dvd_of_dvd_pow (show (ℓ : ℤ) ∣ 2 ^ 2 by simpa using h4)
          have : ℓ ∣ 2 := by exact_mod_cast h2
          exact hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp this)
        · exact hℓq (hℓP.dvd_of_dvd_pow hqm)
      have hUsub0 : lucasU (lucasSubParams P m) ℓ ≠ 0 := by
        intro h0
        rw [lucasU_mul_eq, h0, mul_zero] at hUmℓ0
        exact hUmℓ0 rfl
      have hval := padicValInt_eq_one_of_odd_prime (lucasSubParams P m) hℓ hℓ2 hℓDm hℓVm
        hUsub0 (Or.inr hℓ2Dm)
      rw [lucasU_mul_eq, padicValInt.mul hUm0 hUsub0, hval]
  have hcop_mul (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) (hℓk : ¬ ℓ ∣ k) :
      padicValInt ℓ (lucasU P (m * k)) = padicValInt ℓ (lucasU P m) := by
    have hUm0 : lucasU P m ≠ 0 := hUne m hm
    have hUmk0 : lucasU P (m * k) ≠ 0 := hUne (m * k) (Nat.mul_pos hm hk)
    have hUsub0 : lucasU (lucasSubParams P m) k ≠ 0 := by
      intro h0
      rw [lucasU_mul_eq, h0, mul_zero] at hUmk0
      exact hUmk0 rfl
    have hndvd : ¬ (ℓ : ℤ) ∣ lucasU (lucasSubParams P m) k := by
      by_cases hℓ2 : ℓ = 2
      · subst hℓ2
        obtain ⟨_, hq2⟩ := dvd_two_p_not_q_of_two_dvd_discr P hcop hℓD
        have hV2 : (2 : ℤ) ∣ (lucasSubParams P m).p := by
          have h4 : (2 : ℤ) ∣ lucasV P m ^ 2 := by
            rw [lucasV_sq_eq]
            exact dvd_add (dvd_mul_of_dvd_left hℓD _) (dvd_mul_of_dvd_left (by norm_num) _)
          exact hℓP.dvd_of_dvd_pow h4
        have hQm2 : ¬ (2 : ℤ) ∣ (lucasSubParams P m).q := fun h => hq2 (hℓP.dvd_of_dvd_pow h)
        intro hd
        have hk2 : (2 : ℤ) ∣ (k : ℤ) :=
          Int.modEq_zero_iff_dvd.mp
            ((lucasU_modEq_two_of_even_p (lucasSubParams P m) hV2 hQm2 k).symm.trans
              (Int.modEq_zero_iff_dvd.mpr hd))
        exact hℓk (by exact_mod_cast hk2)
      · obtain ⟨_, hℓq⟩ := not_dvd_p_and_q_of_odd_prime_dvd_discr P hcop hℓ hℓ2 hℓD
        have hDm : (lucasSubParams P m).p ^ 2 - 4 * (lucasSubParams P m).q =
            (P.p ^ 2 - 4 * P.q) * lucasU P m ^ 2 := by
          dsimp [lucasSubParams]; linarith [lucasV_sq_eq P m]
        have hℓDm : (ℓ : ℤ) ∣ (lucasSubParams P m).p ^ 2 - 4 * (lucasSubParams P m).q := by
          rw [hDm]; exact dvd_mul_of_dvd_left hℓD _
        have hℓVm : ¬ (ℓ : ℤ) ∣ (lucasSubParams P m).p := by
          intro hV
          have h4qm : (ℓ : ℤ) ∣ 4 * P.q ^ m := by
            have : (lucasSubParams P m).p ^ 2 - (P.p ^ 2 - 4 * P.q) * lucasU P m ^ 2 =
                4 * P.q ^ m := by
              dsimp [lucasSubParams]; linarith [lucasV_sq_eq P m]
            rw [← this]
            exact dvd_sub (dvd_pow hV (by norm_num : 2 ≠ 0)) (dvd_mul_of_dvd_left hℓD _)
          rcases hℓP.dvd_or_dvd h4qm with h4 | hqm
          · have h2 : (ℓ : ℤ) ∣ 2 :=
              hℓP.dvd_of_dvd_pow (show (ℓ : ℤ) ∣ 2 ^ 2 by simpa using h4)
            have : ℓ ∣ 2 := by exact_mod_cast h2
            exact hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp this)
          · exact hℓq (hℓP.dvd_of_dvd_pow hqm)
        intro hd
        have hmod := lucasU_modEq_of_dvd_discr (lucasSubParams P m) hℓDm hk
        have hd2 : (ℓ : ℤ) ∣ (k : ℤ) * (lucasSubParams P m).p ^ (k - 1) :=
          Int.modEq_zero_iff_dvd.mp
            (hmod.symm.trans (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd _)))
        rcases hℓP.dvd_or_dvd hd2 with hk' | hV'
        · exact hℓk (by exact_mod_cast hk')
        · exact hℓVm (hℓP.dvd_of_dvd_pow hV')
    rw [lucasU_mul_eq, padicValInt.mul hUm0 hUsub0,
      padicValInt.eq_zero_of_not_dvd hndvd, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro hℓn
    have hn0 : n ≠ 0 := by omega
    have hnZ : (n : ℤ) ≠ 0 := by exact_mod_cast hn0
    have ha_eq : padicValNat ℓ n = padicValInt ℓ (n : ℤ) := by
      rw [Nat.padicValNat_def, padicValInt.of_nat]
    rw [ha_eq]
    set a := padicValInt ℓ (n : ℤ)
    have ha1 : 1 ≤ a := by
      have := (padicValInt_dvd_iff (p := ℓ) 1 (n : ℤ)).mp (by simpa using (show (ℓ : ℤ) ∣ n by
        exact_mod_cast hℓn))
      exact this.resolve_left hnZ
    have hpow_dvd : ℓ ^ a ∣ n := by
      have : (ℓ : ℤ) ^ a ∣ (n : ℤ) := padicValInt_dvd (n : ℤ)
      exact_mod_cast this
    obtain ⟨k, hk_eq⟩ := hpow_dvd
    have hk1 : 1 ≤ k := by
      by_contra! hk0
      have : k = 0 := by omega
      rw [this, mul_zero] at hk_eq
      exact hn0 hk_eq
    have hℓk : ¬ ℓ ∣ k := by
      intro hdiv
      have h1 : (ℓ : ℤ) ^ (a + 1) ∣ (n : ℤ) := by
        have : ℓ ^ (a + 1) ∣ n := by
          rw [hk_eq, pow_succ]
          exact mul_dvd_mul_left (ℓ ^ a) hdiv
        exact_mod_cast this
      have hle : a + 1 ≤ a :=
        ((padicValInt_dvd_iff (p := ℓ) (a + 1) (n : ℤ)).mp h1).resolve_left hnZ
      omega
    have hpow_val : ∀ r : ℕ, 1 ≤ r →
        padicValInt ℓ (lucasU P (ℓ ^ r)) = r + padicValInt ℓ (lucasU P ℓ) - 1 := by
      intro r hr
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      induction t with
      | zero => simp
      | succ t ih =>
        rw [pow_succ, hstep_mul (ℓ ^ (t + 1)) (Nat.one_le_pow _ _ hℓ.pos)
          (dvd_pow_self ℓ (Nat.succ_ne_zero t)), ih (by omega)]
        omega
    rw [hk_eq, hcop_mul (ℓ ^ a) k (Nat.one_le_pow _ _ hℓ.pos) hk1 hℓk, hpow_val a ha1]
  · intro hℓn
    have hndvd : ¬ (ℓ : ℤ) ∣ lucasU P n := by
      by_cases hℓ2 : ℓ = 2
      · subst hℓ2
        obtain ⟨hp2, hq2⟩ := dvd_two_p_not_q_of_two_dvd_discr P hcop hℓD
        intro hd
        have : (2 : ℤ) ∣ (n : ℤ) := Int.modEq_zero_iff_dvd.mp
          ((lucasU_modEq_two_of_even_p P hp2 hq2 n).symm.trans (Int.modEq_zero_iff_dvd.mpr hd))
        exact hℓn (by exact_mod_cast this)
      · obtain ⟨hℓp, _⟩ := not_dvd_p_and_q_of_odd_prime_dvd_discr P hcop hℓ hℓ2 hℓD
        intro hd
        have hmod := lucasU_modEq_of_dvd_discr P hℓD hn
        have hd2 : (ℓ : ℤ) ∣ (n : ℤ) * P.p ^ (n - 1) :=
          Int.modEq_zero_iff_dvd.mp
            (hmod.symm.trans (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd _)))
        rcases hℓP.dvd_or_dvd hd2 with hn' | hp'
        · exact hℓn (by exact_mod_cast hn')
        · exact hℓp (hℓP.dvd_of_dvd_pow hp')
    exact padicValInt.eq_zero_of_not_dvd hndvd
  · intro hℓ5
    have hℓ2 : ℓ ≠ 2 := by omega
    obtain ⟨hℓp, _⟩ := not_dvd_p_and_q_of_odd_prime_dvd_discr P hcop hℓ hℓ2 hℓD
    exact padicValInt_eq_one_of_odd_prime P hℓ hℓ2 hℓD hℓp (hUne ℓ hℓ.one_le) (Or.inl hℓ5)

/-! ### Section 2: `lucasV_quadratic_eq_pm_discr_zpow` -/

private theorem lucasV_neg_one_ge_pow (P : LucasSequenceParams) (hy : P.q = -1)
    (hx : 0 < P.p) : ∀ n : ℕ, 1 ≤ n → P.p ^ n ≤ lucasV P n := by
  intro n hn
  induction n using Nat.twoStepInduction with
  | zero => omega
  | one => simp [lucasV]
  | more n ih0 ih1 =>
    by_cases hn0 : n = 0
    · subst hn0
      have : lucasV P 2 = P.p ^ 2 + 2 := by
        change P.p * lucasV P 1 - P.q * lucasV P 0 = P.p ^ 2 + 2
        simp [lucasV, hy]; ring
      simp [this]
    · have hV : lucasV P (n + 2) = P.p * lucasV P (n + 1) + lucasV P n := by
        change P.p * lucasV P (n + 1) - P.q * lucasV P n = _
        rw [hy]; ring
      have h0 : 0 ≤ lucasV P n := le_trans (by positivity) (ih0 (by omega))
      have h1 : P.p ^ (n + 1) ≤ lucasV P (n + 1) := ih1 (by omega)
      rw [hV, pow_succ']
      nlinarith

private theorem lucasV_neg_one_ge_three_of_two_le (P : LucasSequenceParams) (hy : P.q = -1)
    (hx : 0 < P.p) : ∀ n : ℕ, 2 ≤ n → 3 ≤ lucasV P n := by
  intro n hn
  induction n using Nat.twoStepInduction with
  | zero => omega
  | one => omega
  | more n ih0 ih1 =>
    have hV : lucasV P (n + 2) = P.p * lucasV P (n + 1) + lucasV P n := by
      change P.p * lucasV P (n + 1) - P.q * lucasV P n = _
      rw [hy]; ring
    by_cases hn0 : n = 0
    · subst hn0
      have : lucasV P 2 = P.p ^ 2 + 2 := by
        change P.p * lucasV P 1 - P.q * lucasV P 0 = P.p ^ 2 + 2
        simp [lucasV, hy]; ring
      nlinarith
    · by_cases hn1 : n = 1
      · subst hn1
        have hV2 : lucasV P 2 = P.p ^ 2 + 2 := by
          change P.p * lucasV P 1 - P.q * lucasV P 0 = P.p ^ 2 + 2
          simp [lucasV, hy]; ring
        rw [hV, hV2]
        simp only [lucasV]
        nlinarith
      · have h0 := ih0 (by omega)
        have h1 := ih1 (by omega)
        rw [hV]
        nlinarith

/-! ### Section 3: `one_add_two_mul_pow_eq_lucasU_pow_iff` -/

private theorem int_modEq_sum {ι : Type*} (s : Finset ι) {f g : ι → ℤ} {m : ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD m]) : ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem lucasU_odd_modEq (P : LucasSequenceParams) (j : ℕ) :
    lucasU P (2 * j + 1) ≡ (-P.q) ^ j [ZMOD P.p] := by
  induction j with
  | zero => simp [lucasU]
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, lucasU_add_two, pow_succ', neg_mul]
    simpa only [zero_sub] using
      (dvd_mul_right P.p (lucasU P (2 * j + 2))).modEq_zero_int.sub (ih.mul_left P.q)

private theorem lucasV_even_modEq (P : LucasSequenceParams) (j : ℕ) :
    lucasV P (2 * j) ≡ 2 * (-P.q) ^ j [ZMOD P.p] := by
  induction j with
  | zero => simp [lucasV]
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_succ']
    change P.p * lucasV P (2 * j + 1) - P.q * lucasV P (2 * j) ≡ _ [ZMOD P.p]
    have h1 : P.p * lucasV P (2 * j + 1) - P.q * lucasV P (2 * j) ≡
        0 - P.q * (2 * (-P.q) ^ j) [ZMOD P.p] :=
      (dvd_mul_right P.p (lucasV P (2 * j + 1))).modEq_zero_int.sub (ih.mul_left P.q)
    simpa only [zero_sub, show -(P.q * (2 * (-P.q) ^ j)) = 2 * (-P.q * (-P.q) ^ j) by ring]
      using h1

private theorem lucasV_even_modEq_four_of_even_p (P : LucasSequenceParams)
    (hp : (2 : ℤ) ∣ P.p) (hq : P.q = 1 ∨ P.q = -1) (j : ℕ) :
    lucasV P (2 * j) ≡ 2 [ZMOD 4] := by
  have hoddV (m : ℕ) : (2 : ℤ) ∣ lucasV P (2 * m + 1) :=
    hp.trans ((p_dvd_lucasU_two_mul_and_lucasV_of_odd P).2 (2 * m + 1) ⟨m, rfl⟩)
  induction j with
  | zero => simp [lucasV]
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 2 by omega]
    change P.p * lucasV P (2 * j + 1) - P.q * lucasV P (2 * j) ≡ 2 [ZMOD 4]
    have h4 : (4 : ℤ) ∣ P.p * lucasV P (2 * j + 1) := by
      simpa using mul_dvd_mul hp (hoddV j)
    have h1 := (Int.modEq_zero_iff_dvd.mpr h4).sub (ih.mul_left P.q)
    rcases hq with hq1 | hq1
    · rw [hq1] at h1 ⊢
      exact h1.trans (show (0 : ℤ) - 1 * 2 ≡ 2 [ZMOD 4] by decide)
    · rw [hq1] at h1 ⊢
      exact h1.trans (show (0 : ℤ) - (-1) * 2 ≡ 2 [ZMOD 4] by decide)

private theorem dvd_two_of_dvd_two_mul_pow_and_modEq_pm_two {d x : ℤ} {p : ℕ}
    (hd : d ∣ 2 * x ^ p) (hmod : d ≡ 2 [ZMOD x] ∨ d ≡ -2 [ZMOD x])
    (h4 : (2 : ℤ) ∣ x → ¬ (4 : ℤ) ∣ d) : d ∣ 2 := by
  by_cases hx2 : (2 : ℤ) ∣ x
  · have hd2 : (2 : ℤ) ∣ d := by
      rcases hmod with h | h
      · have h' : (2 : ℤ) ∣ d - 2 := hx2.trans h.symm.dvd
        exact by simpa using dvd_add h' (dvd_refl (2 : ℤ))
      · have h' : (2 : ℤ) ∣ d - (-2) := hx2.trans h.symm.dvd
        exact by simpa using dvd_sub h' (dvd_refl (2 : ℤ))
    obtain ⟨t, rfl⟩ := hd2
    obtain ⟨u, rfl⟩ := hx2
    have ht_odd : ¬ (2 : ℤ) ∣ t := fun h =>
      h4 (dvd_mul_right 2 u) (by obtain ⟨s, rfl⟩ := h; exact ⟨s, by ring⟩)
    have ht_cop_u : IsCoprime t u := by
      rcases hmod with h | h
      · obtain ⟨k, hk⟩ := h.symm.dvd
        refine ⟨1, -k, ?_⟩
        linarith
      · obtain ⟨k, hk⟩ := h.symm.dvd
        refine ⟨-1, k, ?_⟩
        linarith
    have ht_cop_2 : IsCoprime t 2 := by
      obtain ⟨a, ha⟩ : ∃ a : ℤ, t = 2 * a + 1 := ⟨t / 2, by omega⟩
      exact ⟨1, -a, by linarith⟩
    have ht_cop : IsCoprime t (2 * u) := ht_cop_2.mul_right ht_cop_u
    have ht_dvd : t ∣ (2 * u) ^ p :=
      (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp hd
    have ht1 : t ∣ 1 := by
      have hmul : t ∣ (2 * u) ^ p * 1 := by simpa using ht_dvd
      exact (ht_cop.pow_right (n := p)).dvd_of_dvd_mul_left hmul
    exact mul_dvd_mul_left 2 ht1
  · have h2cop : IsCoprime (2 : ℤ) x := by
      obtain ⟨a, ha⟩ : ∃ a : ℤ, x = 2 * a + 1 := ⟨x / 2, by omega⟩
      exact ⟨-a, 1, by linarith⟩
    have hdcop : IsCoprime d x := by
      rcases hmod with h | h
      · obtain ⟨k, hk⟩ := h.symm.dvd
        obtain ⟨a, b, hab⟩ := h2cop
        exact ⟨a, b - a * k, by linear_combination hab + a * hk⟩
      · obtain ⟨k, hk⟩ := h.symm.dvd
        obtain ⟨a, b, hab⟩ := h2cop
        exact ⟨-a, b + a * k, by linear_combination hab - a * hk⟩
    exact (hdcop.pow_right (n := p)).dvd_of_dvd_mul_right hd

private theorem lucasU_odd_add_sub_q_pow (P : LucasSequenceParams) (m : ℕ) :
    lucasU P (2 * m + 1) + P.q ^ m = lucasU P (m + 1) * lucasV P m ∧
    lucasU P (2 * m + 1) - P.q ^ m = lucasU P m * lucasV P (m + 1) := by
  have h1 : lucasU P (2 * m + 1) = lucasU P (m + 1) * lucasV P m - P.q ^ m := by
    have h := lucasU_add_eq_mul_lucasV_sub P (m := m + 1) (n := m) (Nat.le_succ m)
    rw [show m + 1 + m = 2 * m + 1 by omega, show m + 1 - m = 1 by omega,
      show lucasU P 1 = 1 from rfl, mul_one] at h
    exact h
  have h2 := MathlibExt.NumberTheory.Recurrences.KruchininPerminovaHadamardWanted.two_mul_lucasU_add
    P m (m + 1)
  rw [show m + (m + 1) = 2 * m + 1 by omega] at h2
  constructor
  · linarith
  · linarith

private theorem lucasU_ge_three_of_odd_ge_three (P : LucasSequenceParams)
    (hy : (P.q = -1 ∧ 2 ≤ P.p) ∨ (P.q = 1 ∧ 3 ≤ P.p)) {j : ℕ} (hj : 1 ≤ j) :
    3 ≤ lucasU P (2 * j + 1) := by
  have hx1 : 1 ≤ P.p := by rcases hy with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hyabs : |P.q + 1| ≤ P.p := by
    rcases hy with ⟨hq, hp⟩ | ⟨hq, hp⟩
    · rw [hq]; norm_num; omega
    · rw [hq]; norm_num; omega
  have hD : 0 < P.p ^ 2 - 4 * P.q := by
    rcases hy with ⟨hq, hp⟩ | ⟨hq, hp⟩ <;> (rw [hq]; nlinarith)
  have hb := (lucasU_lucasV_alpha_bounds P hx1 hyabs hD (by omega : 2 ≤ 2 * j + 1)).1
  have hα : 1 < ((P.p : ℝ) + Real.sqrt ((P.p : ℝ) ^ 2 - 4 * P.q)) / 2 := by
    have hD' : (0 : ℝ) < (P.p : ℝ) ^ 2 - 4 * P.q := by exact_mod_cast hD
    have hs : 0 < Real.sqrt ((P.p : ℝ) ^ 2 - 4 * P.q) := Real.sqrt_pos.mpr hD'
    have hp2 : (2 : ℝ) ≤ P.p := by
      exact_mod_cast (show 2 ≤ P.p by rcases hy with ⟨_, h⟩ | ⟨_, h⟩ <;> omega)
    linarith
  have hpow : (1 : ℝ) ≤
      (((P.p : ℝ) + Real.sqrt ((P.p : ℝ) ^ 2 - 4 * P.q)) / 2) ^ (2 * j + 1 - 2) :=
    one_le_pow₀ hα.le
  rcases hy with ⟨hq, hp⟩ | ⟨hq, hp⟩
  · have hα2 : (2 : ℝ) < ((P.p : ℝ) + Real.sqrt ((P.p : ℝ) ^ 2 - 4 * P.q)) / 2 := by
      have hs : 2 < Real.sqrt ((P.p : ℝ) ^ 2 - 4 * P.q) :=
        (Real.lt_sqrt (by norm_num)).mpr (by
          rw [hq]; push_cast
          have hp2 : (2 : ℝ) ≤ P.p := by exact_mod_cast hp
          nlinarith)
      have hp2 : (2 : ℝ) ≤ P.p := by exact_mod_cast hp
      linarith
    have hpow2 : (2 : ℝ) ≤
        (((P.p : ℝ) + Real.sqrt ((P.p : ℝ) ^ 2 - 4 * P.q)) / 2) ^ (2 * j + 1 - 2) := by
      have : 1 ≤ 2 * j + 1 - 2 := by omega
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ (((P.p : ℝ) + Real.sqrt ((P.p : ℝ) ^ 2 - 4 * P.q)) / 2) ^ 1 := by simpa using hα2.le
      _ ≤ _ := pow_le_pow_right₀ hα.le this
    have hp2 : (2 : ℝ) ≤ P.p := by exact_mod_cast hp
    have hR : (4 : ℝ) ≤ lucasU P (2 * j + 1) := by nlinarith
    have hZ : (4 : ℤ) ≤ lucasU P (2 * j + 1) := by exact_mod_cast hR
    omega
  · have hp3 : (3 : ℝ) ≤ P.p := by exact_mod_cast hp
    have hR : (3 : ℝ) ≤ lucasU P (2 * j + 1) := by nlinarith
    exact_mod_cast hR

private theorem lucasV_ge_six_of_even_ge_two (P : LucasSequenceParams)
    (hy : (P.q = -1 ∧ 2 ≤ P.p) ∨ (P.q = 1 ∧ 3 ≤ P.p)) {j : ℕ} (hj : 1 ≤ j) :
    6 ≤ lucasV P (2 * j) := by
  have hx1 : 1 ≤ P.p := by rcases hy with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hyabs : |P.q + 1| ≤ P.p := by
    rcases hy with ⟨hq, hp⟩ | ⟨hq, hp⟩
    · rw [hq]; norm_num; omega
    · rw [hq]; norm_num; omega
  have hD : 0 < P.p ^ 2 - 4 * P.q := by
    rcases hy with ⟨hq, hp⟩ | ⟨hq, hp⟩ <;> (rw [hq]; nlinarith)
  have hb := lucasU_lucasV_alpha_bounds P hx1 hyabs hD (by omega : 2 ≤ 2 * j)
  rcases hy with ⟨hq, hp⟩ | ⟨hq, hp⟩
  · have hV := (hb.2.2.2.1 (by omega)).1
    have hα : (2 : ℝ) < ((P.p : ℝ) + Real.sqrt ((P.p : ℝ) ^ 2 - 4 * P.q)) / 2 := by
      have hs : 2 < Real.sqrt ((P.p : ℝ) ^ 2 - 4 * P.q) :=
        (Real.lt_sqrt (by norm_num)).mpr (by
          rw [hq]; push_cast
          have hp2 : (2 : ℝ) ≤ P.p := by exact_mod_cast hp
          nlinarith)
      have hp2 : (2 : ℝ) ≤ P.p := by exact_mod_cast hp
      linarith
    have hpow : (2 : ℝ) ≤
        (((P.p : ℝ) + Real.sqrt ((P.p : ℝ) ^ 2 - 4 * P.q)) / 2) ^ (2 * j - 1) := by
      have : 1 ≤ 2 * j - 1 := by omega
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ (((P.p : ℝ) + Real.sqrt ((P.p : ℝ) ^ 2 - 4 * P.q)) / 2) ^ 1 := by simpa using hα.le
      _ ≤ _ := pow_le_pow_right₀ (by linarith) this
    -- At `j = 1`, `V_2 = x^2 + 2 ≥ 6`; at `j ≥ 2`, `x * α^(2j-1) ≥ 2 * 2^3 = 16`.
    by_cases hj1 : j = 1
    · subst hj1
      have hV2 : lucasV P 2 = P.p ^ 2 + 2 := by
        change P.p * lucasV P 1 - P.q * lucasV P 0 = _
        simp [lucasV, hq]; ring
      rw [hV2]; nlinarith
    · have hpow3 : (8 : ℝ) ≤
          (((P.p : ℝ) + Real.sqrt ((P.p : ℝ) ^ 2 - 4 * P.q)) / 2) ^ (2 * j - 1) := by
        have : 3 ≤ 2 * j - 1 := by omega
        calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ (((P.p : ℝ) + Real.sqrt ((P.p : ℝ) ^ 2 - 4 * P.q)) / 2) ^ 3 :=
          pow_le_pow_left₀ (by norm_num) hα.le 3
        _ ≤ _ := pow_le_pow_right₀ (by linarith) this
      have hp2 : (2 : ℝ) ≤ P.p := by exact_mod_cast hp
      have hR : (16 : ℝ) ≤ lucasV P (2 * j) := by nlinarith
      have hZ : (16 : ℤ) ≤ lucasV P (2 * j) := by exact_mod_cast hR
      omega
  · have hV := (hb.2.2.2.2 (by omega)).1
    have hα : (5 / 2 : ℝ) < ((P.p : ℝ) + Real.sqrt ((P.p : ℝ) ^ 2 - 4 * P.q)) / 2 := by
      have hs : 2 < Real.sqrt ((P.p : ℝ) ^ 2 - 4 * P.q) :=
        (Real.lt_sqrt (by norm_num)).mpr (by
          rw [hq]; push_cast
          have hp3 : (3 : ℝ) ≤ P.p := by exact_mod_cast hp
          nlinarith)
      have hp3 : (3 : ℝ) ≤ P.p := by exact_mod_cast hp
      linarith
    have hpow2 : (25 / 4 : ℝ) ≤
        (((P.p : ℝ) + Real.sqrt ((P.p : ℝ) ^ 2 - 4 * P.q)) / 2) ^ (2 * j) := by
      have : 2 ≤ 2 * j := by omega
      calc (25 / 4 : ℝ) = (5 / 2) ^ 2 := by norm_num
      _ ≤ (((P.p : ℝ) + Real.sqrt ((P.p : ℝ) ^ 2 - 4 * P.q)) / 2) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hα.le 2
      _ ≤ _ := pow_le_pow_right₀ (by linarith) this
    have hR : (6 : ℝ) ≤ lucasV P (2 * j) := by linarith
    exact_mod_cast hR

/-- **Solutions of $1 + 2x^p = U_n^q$ for Lucas sequences with $y = \pm 1$.** Let $x$ be a
positive integer, let $y \in \{1, -1\}$, and let $(U_m)$ be the Lucas sequence with parameters
$(x, y)$, given by $U_0 = 0$, $U_1 = 1$ and $U_{m+2} = x U_{m+1} - y U_m$. For positive integers
$n$, $p$, $q$, the equation $1 + 2x^p = U_n^q$ holds if and only if $(n, p, q, x, y)$ is one of
$(4, p, 1, 1, -1)$, $(1 + 2^{p+1}, p, 1, 2, 1)$, $(3, 2, 2, 2, 1)$, $(3, 1, 1, 2, -1)$ and
$(5, 3, 1, 3, 1)$, where $p$ is arbitrary in the first two.

Since $U_1 = 1$ and $U_2 = x$, this is the case $k = 2$ of the equation
$\sum_{j=1}^k j U_j^p = U_n^q$.

Source: Benjamin Earp-Lynch, Simon Earp-Lynch, Omar Kihel and Puntani Pongsumpun, *Extension of the
Equation ∑ j F_j^p = F_n^q to a Family of Lucas Sequences*, The Fibonacci Quarterly 62 (2024),
no. 3, Theorem 1.1 (`fq-2024-earplynch07182024-thm-1.1`) and Proposition 3.1
(`fq-2024-earplynch07182024-prop-3.1`). -/
public theorem one_add_two_mul_pow_eq_lucasU_pow_iff (P : LucasSequenceParams)
    (hy : P.q = 1 ∨ P.q = -1) (hx : 0 < P.p) {n p q : ℕ} (hn : 0 < n) (hp : 0 < p)
    (hq : 0 < q) :
    1 + 2 * P.p ^ p = lucasU P n ^ q ↔
      (n = 4 ∧ q = 1 ∧ P.p = 1 ∧ P.q = -1) ∨ (n = 1 + 2 ^ (p + 1) ∧ q = 1 ∧ P.p = 2 ∧ P.q = 1) ∨
        (n = 3 ∧ p = 2 ∧ q = 2 ∧ P.p = 2 ∧ P.q = 1) ∨
        (n = 3 ∧ p = 1 ∧ q = 1 ∧ P.p = 2 ∧ P.q = -1) ∨
        (n = 5 ∧ p = 3 ∧ q = 1 ∧ P.p = 3 ∧ P.q = 1) := by
  have hU_two_one (hp2 : P.p = 2) (hq1 : P.q = 1) : ∀ m : ℕ, lucasU P m = (m : ℤ) := by
    intro m
    induction m using Nat.twoStepInduction with
    | zero => simp [lucasU]
    | one => simp [lucasU]
    | more m ih0 ih1 =>
      rw [lucasU_add_two, ih0, ih1, hp2, hq1]; push_cast; ring
  constructor
  · intro heq
    -- Case 1: `P.p = 1 ∧ P.q = 1` (sequence is periodic with values in `{-1, 0, 1}`).
    by_cases h11 : P.p = 1 ∧ P.q = 1
    · rcases h11 with ⟨hp1, hq1⟩
      have hper : ∀ m : ℕ, |lucasU P m| ≤ 1 := by
        have h6 : ∀ m : ℕ, lucasU P (m + 6) = lucasU P m := by
          intro m
          have hstep (r : ℕ) : lucasU P (r + 2) = lucasU P (r + 1) - lucasU P r := by
            rw [lucasU_add_two, hp1, hq1]; ring
          linarith [hstep m, hstep (m + 1), hstep (m + 2), hstep (m + 3), hstep (m + 4)]
        intro m
        induction m using Nat.strong_induction_on with
        | _ m ih =>
          by_cases hm6 : 6 ≤ m
          · rw [show m = (m - 6) + 6 by omega, h6]; exact ih (m - 6) (by omega)
          · have h0 : lucasU P 0 = 0 := rfl
            have h1 : lucasU P 1 = 1 := rfl
            have hstep (r : ℕ) : lucasU P (r + 2) = lucasU P (r + 1) - lucasU P r := by
              rw [lucasU_add_two, hp1, hq1]; ring
            have h2 : lucasU P 2 = 1 := by rw [hstep 0, h1, h0]; norm_num
            have h3 : lucasU P 3 = 0 := by rw [hstep 1, h2, h1]; norm_num
            have h4 : lucasU P 4 = -1 := by rw [hstep 2, h3, h2]; norm_num
            have h5 : lucasU P 5 = -1 := by rw [hstep 3, h4, h3]; norm_num
            interval_cases m <;> simp [h0, h1, h2, h3, h4, h5]
      have hpow_le : |lucasU P n ^ q| ≤ 1 := by
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (hper n)
      rw [hp1, one_pow] at heq
      have h3 : |(3 : ℤ)| ≤ 1 := by
        have : lucasU P n ^ q = 3 := by linarith
        simp [this] at hpow_le
      norm_num at h3
    -- Case 2: `P.p = 1 ∧ P.q = -1` (Fibonacci numbers).
    by_cases h1m : P.p = 1 ∧ P.q = -1
    · rcases h1m with ⟨hp1, hq1⟩
      have h3 : lucasU P n ^ q = 3 := by rw [hp1, one_pow] at heq; linarith
      have hUpos : 0 < lucasU P n := lucasU_pos_of_params P (by omega)
        (by rw [hp1, hq1]; norm_num) hn
      have hq_eq : q = 1 := by
        by_contra hqne
        have hq2 : 2 ≤ q := by omega
        by_cases hU1 : lucasU P n = 1
        · rw [hU1, one_pow] at h3; omega
        · have hU2 : 2 ≤ lucasU P n := by omega
          have h4 : 4 ≤ lucasU P n ^ q := by
            calc (4 : ℤ) = 2 ^ 2 := by norm_num
            _ ≤ lucasU P n ^ 2 := pow_le_pow_left₀ (by norm_num) hU2 2
            _ ≤ lucasU P n ^ q := pow_le_pow_right₀ (by omega) hq2
          omega
      have hUn3 : lucasU P n = 3 := by simpa [hq_eq] using h3
      have h0 : lucasU P 0 = 0 := rfl
      have h1 : lucasU P 1 = 1 := rfl
      have hstep (r : ℕ) : lucasU P (r + 2) = lucasU P (r + 1) + lucasU P r := by
        rw [lucasU_add_two, hp1, hq1]; ring
      have h2 : lucasU P 2 = 1 := by rw [hstep 0, h1, h0]; norm_num
      have h3' : lucasU P 3 = 2 := by rw [hstep 1, h2, h1]; norm_num
      have h4 : lucasU P 4 = 3 := by rw [hstep 2, h3', h2]; norm_num
      have h5 : ∀ m : ℕ, 5 ≤ m → 5 ≤ lucasU P m := by
        intro m hm
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
        induction r with
        | zero =>
          have : lucasU P 5 = 5 := by rw [hstep 3, h4, h3']; norm_num
          simpa using this.ge
        | succ r ih =>
          rw [show r + 1 + 5 = (r + 4) + 2 by omega, hstep (r + 4),
            show (r + 4) + 1 = r + 5 by omega]
          have hnn : 0 ≤ lucasU P (r + 4) :=
            (lucasU_pos_of_params P (by omega) (by rw [hp1, hq1]; norm_num) (by omega)).le
          omega
      have hn4 : n = 4 := by
        by_contra hne
        by_cases hn5 : 5 ≤ n
        · have := h5 n hn5; omega
        · interval_cases n <;> omega
      exact Or.inl ⟨hn4, hq_eq, hp1, hq1⟩
    -- Case 3: `P.p = 2 ∧ P.q = 1` (`U_n = n`, so `1 + 2^(p+1) = n^q`).
    by_cases h21 : P.p = 2 ∧ P.q = 1
    · rcases h21 with ⟨hp2, hq1⟩
      rw [hU_two_one hp2 hq1 n, hp2] at heq
      have heqN : 1 + 2 ^ (p + 1) = n ^ q := by
        have : (1 + 2 ^ (p + 1) : ℤ) = (n : ℤ) ^ q := by
          rw [pow_succ']; linarith
        exact_mod_cast this
      by_cases hq_one : q = 1
      · rw [hq_one, pow_one] at heqN
        exact Or.inr (Or.inl ⟨heqN.symm, hq_one, hp2, hq1⟩)
      · rcases Nat.even_or_odd q with ⟨r, hr⟩ | hqodd
        · have hr1 : 1 ≤ r := by omega
          set a := n ^ r
          have ha_sq : a ^ 2 = 1 + 2 ^ (p + 1) := by
            dsimp [a]; rw [← pow_mul, show r * 2 = q by omega, heqN]
          have ha2 : 2 ≤ a := by
            have : 1 + 2 ^ (p + 1) ≥ 5 := by
              have : 2 ^ 2 ≤ 2 ^ (p + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
              omega
            nlinarith
          have hprod : (a - 1) * (a + 1) = 2 ^ (p + 1) := by
            have h1 : (a - 1) * (a + 1) + 1 = a ^ 2 := by
              zify [show 1 ≤ a by omega]; ring
            omega
          obtain ⟨u, _, hu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨a + 1, hprod.symm⟩
          obtain ⟨v, _, hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
            ⟨a - 1, by rw [mul_comm]; exact hprod.symm⟩
          have huv : 2 ^ u + 2 = 2 ^ v := by omega
          have hu1 : u = 1 := by
            by_contra hune
            by_cases hu0 : u = 0
            · rw [hu0] at huv
              have hv1 : 1 ≤ v := by
                by_contra hv0
                have hv' : v = 0 := by omega
                rw [hv'] at huv; norm_num at huv
              have h2dvd : 2 ∣ 2 ^ v := dvd_pow_self 2 (by omega)
              omega
            · have hu2 : 2 ≤ u := by omega
              have hv2 : 2 ≤ v := by
                by_contra hvlt
                have : 2 ^ v ≤ 2 := by
                  have : v = 0 ∨ v = 1 := by omega
                  rcases this with rfl | rfl <;> norm_num
                have : 4 ≤ 2 ^ u := by
                  simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) hu2
                omega
              have h4u : 4 ∣ 2 ^ u := by
                have := Nat.pow_dvd_pow 2 hu2; simpa using this
              have h4v : 4 ∣ 2 ^ v := by
                have := Nat.pow_dvd_pow 2 hv2; simpa using this
              have h4_2 : 4 ∣ 2 := by
                rw [show (2 : ℕ) = 2 ^ v - 2 ^ u by omega]
                exact Nat.dvd_sub h4v h4u
              omega
          have ha3 : a = 3 := by rw [hu1] at hu; omega
          have hn3 : n = 3 ∧ r = 1 := by
            by_cases hr1' : r = 1
            · dsimp [a] at ha3; rw [hr1', pow_one] at ha3; exact ⟨ha3, hr1'⟩
            · have hr2 : 2 ≤ r := by omega
              have hn2 : 2 ≤ n := by
                by_contra hn1
                have : n = 1 := by omega
                dsimp [a] at ha3; rw [this, one_pow] at ha3; omega
              have : 4 ≤ n ^ r := by
                calc 4 = 2 ^ 2 := by norm_num
                _ ≤ n ^ 2 := Nat.pow_le_pow_left hn2 2
                _ ≤ n ^ r := Nat.pow_le_pow_right (by omega) hr2
              omega
          have hq2 : q = 2 := by omega
          have hp2' : p = 2 := by
            rw [ha3] at ha_sq
            have h8 : 2 ^ (p + 1) = 2 ^ 3 := by omega
            have := Nat.pow_right_injective (by norm_num : 2 ≤ 2) h8
            omega
          exact Or.inr (Or.inr (Or.inl ⟨hn3.1, hp2', hq2, hp2, hq1⟩))
        · -- `q ≥ 3` odd: `n^q - 1 = (n - 1) * ∑_{i < q} n^i = 2^(p+1)`, but the sum is odd > 1.
          have hq3 : 3 ≤ q := by obtain ⟨r, rfl⟩ := hqodd; omega
          have hn3 : 3 ≤ n := by
            have hn_odd : n % 2 = 1 := by
              by_contra hneven
              have h2n : 2 ∣ n := by omega
              have h2nq : 2 ∣ n ^ q := dvd_pow h2n (by omega)
              have h2p : 2 ∣ 2 ^ (p + 1) := dvd_pow_self 2 (by omega)
              omega
            by_contra hnlt
            have hn1 : n = 1 := by omega
            rw [hn1, one_pow] at heqN
            have : 1 ≤ 2 ^ (p + 1) := Nat.one_le_pow _ _ (by norm_num)
            omega
          have hfac : (∑ i ∈ Finset.range q, (n : ℤ) ^ i) * ((n : ℤ) - 1) = (2 : ℤ) ^ (p + 1) := by
            rw [geom_sum_mul]
            have : ((n : ℤ) ^ q) = 1 + (2 : ℤ) ^ (p + 1) := by exact_mod_cast heqN.symm
            linarith
          have hsum_odd : (∑ i ∈ Finset.range q, (n : ℤ) ^ i) ≡ (q : ℤ) [ZMOD 2] := by
            have hn_odd : (n : ℤ) ≡ 1 [ZMOD 2] := by
              have : 2 ∣ 2 ^ (p + 1) := dvd_pow_self 2 (by omega)
              have hodd : n % 2 = 1 := by
                by_contra hne
                have : 2 ∣ n ^ q := dvd_pow (by omega : 2 ∣ n) (by omega)
                omega
              rw [Int.ModEq]; omega
            calc (∑ i ∈ Finset.range q, (n : ℤ) ^ i)
                ≡ ∑ _i ∈ Finset.range q, (1 : ℤ) [ZMOD 2] :=
                  int_modEq_sum (Finset.range q) fun i _ => by simpa using hn_odd.pow i
              _ = (q : ℤ) := by simp
          have hsum_dvd : (∑ i ∈ Finset.range q, n ^ i) ∣ 2 ^ (p + 1) := by
            have hN : (∑ i ∈ Finset.range q, n ^ i) * (n - 1) = 2 ^ (p + 1) := by
              have h1 : (((∑ i ∈ Finset.range q, n ^ i) * (n - 1) : ℕ) : ℤ) =
                  ((2 ^ (p + 1) : ℕ) : ℤ) := by
                push_cast [Nat.cast_sub (show 1 ≤ n by omega)]
                exact hfac
              exact_mod_cast h1
            exact ⟨n - 1, hN.symm⟩
          obtain ⟨t, _, ht⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hsum_dvd
          have ht0 : t = 0 := by
            by_contra htne
            have h2s : (2 : ℤ) ∣ ∑ i ∈ Finset.range q, (n : ℤ) ^ i := by
              have h2N : 2 ∣ ∑ i ∈ Finset.range q, n ^ i := by
                rw [ht]; exact dvd_pow_self 2 htne
              exact_mod_cast h2N
            have h2q : (2 : ℤ) ∣ (q : ℤ) :=
              Int.modEq_zero_iff_dvd.mp (hsum_odd.symm.trans (Int.modEq_zero_iff_dvd.mpr h2s))
            obtain ⟨r, rfl⟩ := hqodd
            omega
          have hsum1 : ∑ i ∈ Finset.range q, n ^ i = 1 := by simpa [ht0] using ht
          have hsum_ge : 1 + n ≤ ∑ i ∈ Finset.range q, n ^ i := by
            have hsub : {0, 1} ⊆ Finset.range q := by
              intro x hx'
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
              rw [Finset.mem_range]; omega
            have hle := Finset.sum_le_sum_of_subset (f := fun i => n ^ i) hsub
            simpa only [Finset.sum_pair (by decide : 0 ≠ 1), pow_zero, pow_one] using hle
          omega
    -- Main case: `(P.q = -1 ∧ 2 ≤ P.p) ∨ (P.q = 1 ∧ 3 ≤ P.p)`.
    have hmain : (P.q = -1 ∧ 2 ≤ P.p) ∨ (P.q = 1 ∧ 3 ≤ P.p) := by
      rcases hy with hq1 | hq1
      · right; exact ⟨hq1, by omega⟩
      · left; exact ⟨hq1, by omega⟩
    have hx2 : 2 ≤ P.p := by rcases hmain with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    -- `n` must be odd and `n ≥ 3`.
    have hn_odd : Odd n := by
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | hodd
      · rw [← two_mul] at heq
        have hp_dvd : P.p ∣ lucasU P (2 * m) := (p_dvd_lucasU_two_mul_and_lucasV_of_odd P).1 m
        have hp_dvd_rhs : P.p ∣ lucasU P (2 * m) ^ q := dvd_pow hp_dvd (by omega)
        have hp_dvd_lhs : P.p ∣ 2 * P.p ^ p := dvd_mul_of_dvd_right (dvd_pow_self P.p (by omega)) 2
        have hp_dvd_one : P.p ∣ 1 := by
          have : P.p ∣ (1 + 2 * P.p ^ p) - 2 * P.p ^ p := by
            rw [heq]; exact dvd_sub hp_dvd_rhs hp_dvd_lhs
          simpa using this
        have := Int.le_of_dvd (by norm_num) hp_dvd_one
        omega
      · exact hodd
    obtain ⟨m, rfl⟩ := hn_odd
    have hm1 : 1 ≤ m := by
      by_contra hm0
      have hm' : m = 0 := by omega
      rw [hm'] at heq
      simp only [mul_zero, zero_add, show lucasU P 1 = 1 from rfl, one_pow] at heq
      have : 1 ≤ P.p ^ p := one_le_pow₀ (by omega)
      omega
    -- `U_{2m+1} - 1 ∣ 2 * P.p ^ p`.
    have hdvd_U : lucasU P (2 * m + 1) - 1 ∣ 2 * P.p ^ p := by
      have h1 : lucasU P (2 * m + 1) - 1 ∣ lucasU P (2 * m + 1) ^ q - 1 ^ q :=
        sub_dvd_pow_sub_pow (lucasU P (2 * m + 1)) 1 q
      rw [one_pow, ← heq] at h1
      simpa using h1
    -- Helper: if `U_{2j+1} ∣ 2 * P.p ^ p`, then `j = 0`.
    have hUodd_zero : ∀ j : ℕ, lucasU P (2 * j + 1) ∣ 2 * P.p ^ p → j = 0 := by
      intro j hj
      by_contra hjne
      have hmod := lucasU_odd_modEq P j
      have hunit : (-P.q) ^ j = 1 ∨ (-P.q) ^ j = -1 := by
        rcases hy with hq1 | hq1
        · rw [hq1]; exact neg_one_pow_eq_or ℤ j
        · rw [hq1]; left; simp
      have hcop : IsCoprime (lucasU P (2 * j + 1)) P.p := by
        rcases hunit with hu | hu
        · rw [hu] at hmod
          obtain ⟨k, hk⟩ := hmod.symm.dvd
          exact ⟨1, -k, by linarith⟩
        · rw [hu] at hmod
          obtain ⟨k, hk⟩ := hmod.symm.dvd
          exact ⟨-1, k, by linarith⟩
      have hdvd2 : lucasU P (2 * j + 1) ∣ 2 := (hcop.pow_right (n := p)).dvd_of_dvd_mul_right hj
      have hge3 := lucasU_ge_three_of_odd_ge_three P hmain (by omega : 1 ≤ j)
      have hle2 := Int.le_of_dvd (by norm_num) hdvd2
      omega
    -- Helper: `V_{2j} ∣ 2 * P.p ^ p` is impossible for `j ≥ 1`.
    have hVeven_false : ∀ j : ℕ, 1 ≤ j → ¬ lucasV P (2 * j) ∣ 2 * P.p ^ p := by
      intro j hj hdiv
      have hmod := lucasV_even_modEq P j
      have hmod2 : lucasV P (2 * j) ≡ 2 [ZMOD P.p] ∨ lucasV P (2 * j) ≡ -2 [ZMOD P.p] := by
        rcases hy with hq1 | hq1
        · rw [hq1] at hmod
          rcases neg_one_pow_eq_or ℤ j with hu | hu
          · left; simpa [hu] using hmod
          · right; simpa [hu] using hmod
        · rw [hq1] at hmod; left; simpa using hmod
      have h4 : (2 : ℤ) ∣ P.p → ¬ (4 : ℤ) ∣ lucasV P (2 * j) := by
        intro h2p h4V
        have h24 := lucasV_even_modEq_four_of_even_p P h2p hy j
        have : (4 : ℤ) ∣ 2 := Int.modEq_zero_iff_dvd.mp
          (h24.symm.trans (Int.modEq_zero_iff_dvd.mpr h4V))
        omega
      have hdvd2 : lucasV P (2 * j) ∣ 2 :=
        dvd_two_of_dvd_two_mul_pow_and_modEq_pm_two hdiv hmod2 h4
      have hge6 := lucasV_ge_six_of_even_ge_two P hmain hj
      have hle2 := Int.le_of_dvd (by norm_num) hdvd2
      omega
    -- Factor `U_{2m+1} - 1` into `U_m * V_{m+1}` or `U_{m+1} * V_m`, forcing `m ∈ {1, 2}`.
    have hm12 : m = 1 ∨ m = 2 := by
      have hfac := lucasU_odd_add_sub_q_pow P m
      have hqm : P.q ^ m = 1 ∨ P.q ^ m = -1 := by
        rcases hy with hq1 | hq1
        · left; rw [hq1, one_pow]
        · rw [hq1]; exact neg_one_pow_eq_or ℤ m
      have hcases : lucasU P m ∣ 2 * P.p ^ p ∨ lucasU P (m + 1) ∣ 2 * P.p ^ p := by
        rcases hqm with h1 | hm1'
        · left
          have hsub : lucasU P (2 * m + 1) - 1 = lucasU P m * lucasV P (m + 1) := by
            linarith [hfac.2]
          exact (dvd_mul_right _ _).trans (hsub ▸ hdvd_U)
        · right
          have hsub : lucasU P (2 * m + 1) - 1 = lucasU P (m + 1) * lucasV P m := by
            linarith [hfac.1]
          exact (dvd_mul_right _ _).trans (hsub ▸ hdvd_U)
      rcases hcases with hm_dvd | hm1_dvd
      · rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · rw [← two_mul, (lucasU_two_mul_and_lucasU_dvd P).1 r] at hm_dvd
          rcases Nat.even_or_odd r with ⟨s, rfl⟩ | ⟨s, rfl⟩
          · rw [← two_mul] at hm_dvd
            exact absurd ((dvd_mul_left _ _).trans hm_dvd) (hVeven_false s (by omega))
          · have hs0 := hUodd_zero s ((dvd_mul_right _ _).trans hm_dvd)
            right; omega
        · have hr0 := hUodd_zero r hm_dvd
          left; omega
      · rcases Nat.even_or_odd (m + 1) with ⟨r, hr⟩ | ⟨r, hr⟩
        · rw [hr, ← two_mul, (lucasU_two_mul_and_lucasU_dvd P).1 r] at hm1_dvd
          rcases Nat.even_or_odd r with ⟨s, rfl⟩ | ⟨s, rfl⟩
          · rw [← two_mul] at hm1_dvd
            exact absurd ((dvd_mul_left _ _).trans hm1_dvd) (hVeven_false s (by omega))
          · have hs0 := hUodd_zero s ((dvd_mul_right _ _).trans hm1_dvd)
            left; omega
        · rw [hr] at hm1_dvd
          have hr0 := hUodd_zero r hm1_dvd
          omega
    -- Solve `m = 1` (`n = 3`) and `m = 2` (`n = 5`).
    rcases hm12 with rfl | rfl
    · -- `n = 3`: `U_3 = P.p ^ 2 - P.q`.
      have hU3 : lucasU P 3 = P.p ^ 2 - P.q := by
        have h0 : lucasU P 0 = 0 := rfl
        have h1 : lucasU P 1 = 1 := rfl
        have h2 : lucasU P 2 = P.p := by rw [lucasU_add_two, h1, h0]; ring
        rw [lucasU_add_two, h2, h1]; ring
      rw [show 2 * 1 + 1 = 3 by norm_num, hU3] at heq hdvd_U
      rcases hmain with ⟨hqm1, hx2'⟩ | ⟨hq1, hx3'⟩
      · -- `P.q = -1`: `1 + 2 * P.p ^ p = (P.p ^ 2 + 1) ^ q`.
        rw [hqm1] at heq
        have heq' : 1 + 2 * P.p ^ p = (P.p ^ 2 + 1) ^ q := by
          simpa only [sub_neg_eq_add] using heq
        by_cases hq_one : q = 1
        · rw [hq_one, pow_one] at heq'
          have h2p : 2 * P.p ^ p = P.p ^ 2 := by linarith
          by_cases hp1 : p = 1
          · rw [hp1, pow_one] at h2p
            have hx_eq : P.p = 2 := by nlinarith only [h2p, hx2']
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hp1, hq_one, hx_eq, hqm1⟩)))
          · have hp2 : 2 ≤ p := by omega
            have hge : P.p ^ 2 ≤ P.p ^ p := pow_le_pow_right₀ (by omega) hp2
            nlinarith only [h2p, hge, hx2']
        · rcases Nat.even_or_odd q with ⟨r, hr⟩ | hqodd
          · have hr1 : 1 ≤ r := by omega
            set a := (P.p ^ 2 + 1) ^ r
            have ha_sq : a ^ 2 - 1 = 2 * P.p ^ p := by
              dsimp [a]; rw [← pow_mul, show r * 2 = q by omega, ← heq']; ring
            have hprod : (a - 1) * (a + 1) = 2 * P.p ^ p := by linarith [ha_sq]
            have ha_mod : a ≡ 1 [ZMOD P.p] := by
              dsimp [a]
              have hbase : P.p ^ 2 + 1 ≡ 1 [ZMOD P.p] := by
                rw [Int.modEq_iff_dvd]; exact ⟨-P.p, by ring⟩
              simpa using hbase.pow r
            have ha1_mod : a + 1 ≡ 2 [ZMOD P.p] := by
              simpa using ha_mod.add_right 1
            have h4 : (2 : ℤ) ∣ P.p → ¬ (4 : ℤ) ∣ a + 1 := by
              intro h2p h4a
              have hbase4 : P.p ^ 2 + 1 ≡ 1 [ZMOD 4] := by
                obtain ⟨t, ht⟩ := h2p
                rw [ht, Int.modEq_iff_dvd]; exact ⟨-t ^ 2, by ring⟩
              have ha4 : a + 1 ≡ 2 [ZMOD 4] := by
                simpa [a] using (hbase4.pow r).add_right 1
              have : (4 : ℤ) ∣ 2 := Int.modEq_zero_iff_dvd.mp
                (ha4.symm.trans (Int.modEq_zero_iff_dvd.mpr h4a))
              omega
            have hdvd2 : a + 1 ∣ 2 :=
              dvd_two_of_dvd_two_mul_pow_and_modEq_pm_two ⟨a - 1, by linarith⟩ (Or.inl ha1_mod) h4
            have ha_ge : 5 ≤ a := by
              have h5 : 5 ≤ P.p ^ 2 + 1 := by nlinarith only [hx2']
              calc (5 : ℤ) = 5 ^ 1 := by norm_num
              _ ≤ (P.p ^ 2 + 1) ^ 1 := by simpa using h5
              _ ≤ (P.p ^ 2 + 1) ^ r := pow_le_pow_right₀ (by omega) hr1
            have hle2 := Int.le_of_dvd (by norm_num) hdvd2
            omega
          · -- `q ≥ 3` odd: `2 * P.p ^ p = P.p ^ 2 * ∑_{i < q} (P.p^2 + 1)^i`, sum is odd!
            have hq3 : 3 ≤ q := by obtain ⟨r, rfl⟩ := hqodd; omega
            have hp2 : 2 ≤ p := by
              by_contra hplt
              have hp1 : p = 1 := by omega
              rw [hp1, pow_one] at heq'
              have hge : (P.p ^ 2 + 1) ^ 3 ≤ (P.p ^ 2 + 1) ^ q :=
                pow_le_pow_right₀ (by nlinarith only [hx2']) hq3
              have hcube : 1 + 2 * P.p < (P.p ^ 2 + 1) ^ 3 := by
                have h5 : 5 ≤ P.p ^ 2 + 1 := by nlinarith only [hx2']
                have h25 : 25 ≤ (P.p ^ 2 + 1) ^ 2 := by nlinarith only [h5]
                nlinarith only [hx2', h5, h25]
              linarith only [heq', hge, hcube]
            have hgeom : (∑ i ∈ Finset.range q, (P.p ^ 2 + 1) ^ i) * P.p ^ 2 = 2 * P.p ^ p := by
              have h1 := geom_sum_mul (P.p ^ 2 + 1) q
              simp only [add_sub_cancel_right] at h1
              linarith [h1, heq']
            have hsum_eq : ∑ i ∈ Finset.range q, (P.p ^ 2 + 1) ^ i = 2 * P.p ^ (p - 2) := by
              have hpp : 2 * P.p ^ p = 2 * P.p ^ (p - 2) * P.p ^ 2 := by
                rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hp2]
              rw [hpp] at hgeom
              exact mul_right_cancel₀ (by positivity : P.p ^ 2 ≠ 0) hgeom
            have h2sum : (2 : ℤ) ∣ ∑ i ∈ Finset.range q, (P.p ^ 2 + 1) ^ i := by
              rw [hsum_eq]; exact dvd_mul_right 2 _
            rcases Int.even_or_odd P.p with ⟨t, ht⟩ | ⟨t, ht⟩
            · have hbase : P.p ^ 2 + 1 ≡ 1 [ZMOD 2] := by
                rw [ht, Int.modEq_iff_dvd]; exact ⟨-(2 * t ^ 2), by ring⟩
              have hmod : ∑ i ∈ Finset.range q, (P.p ^ 2 + 1) ^ i ≡ (q : ℤ) [ZMOD 2] := by
                calc _ ≡ ∑ _i ∈ Finset.range q, (1 : ℤ) [ZMOD 2] :=
                      int_modEq_sum (Finset.range q) fun i _ => by simpa using hbase.pow i
                  _ = (q : ℤ) := by simp
              have h2q : (2 : ℤ) ∣ (q : ℤ) :=
                Int.modEq_zero_iff_dvd.mp (hmod.symm.trans (Int.modEq_zero_iff_dvd.mpr h2sum))
              obtain ⟨r, rfl⟩ := hqodd; omega
            · rw [show q = (q - 1) + 1 by omega, Finset.sum_range_succ'] at h2sum
              simp only [pow_zero] at h2sum
              have h2base : (2 : ℤ) ∣ P.p ^ 2 + 1 := ⟨2 * t ^ 2 + 2 * t + 1, by rw [ht]; ring⟩
              have h2tail : (2 : ℤ) ∣ ∑ i ∈ Finset.range (q - 1), (P.p ^ 2 + 1) ^ (i + 1) :=
                Finset.dvd_sum fun i _ => dvd_pow h2base (Nat.succ_ne_zero i)
              have h2_1 : (2 : ℤ) ∣ 1 := by
                simpa using dvd_sub h2sum h2tail
              omega
      · -- `P.q = 1`, `P.p ≥ 3`: `P.p ^ 2 - 2 ∣ 2 * P.p ^ p`, impossible.
        rw [hq1] at hdvd_U
        have hdiv : P.p ^ 2 - 2 ∣ 2 * P.p ^ p := by simpa [sub_sub] using hdvd_U
        have hmod : P.p ^ 2 - 2 ≡ -2 [ZMOD P.p] := by
          rw [Int.modEq_iff_dvd]; exact ⟨-P.p, by ring⟩
        have h4 : (2 : ℤ) ∣ P.p → ¬ (4 : ℤ) ∣ P.p ^ 2 - 2 := by
          intro h2p h4d
          obtain ⟨t, ht⟩ := h2p
          have : (4 : ℤ) ∣ 2 := by
            have h := dvd_sub (⟨t ^ 2, by rw [ht]; ring⟩ : (4 : ℤ) ∣ P.p ^ 2) h4d
            simp at h
          omega
        have hdvd2 : P.p ^ 2 - 2 ∣ 2 :=
          dvd_two_of_dvd_two_mul_pow_and_modEq_pm_two hdiv (Or.inr hmod) h4
        have hle2 := Int.le_of_dvd (by norm_num) hdvd2
        nlinarith only [hle2, hx3']
    · -- `n = 5`: `U_5 - 1 = P.p ^ 2 * (P.p ^ 2 - 3 * P.q) ∣ 2 * P.p ^ p`.
      have hU5 : lucasU P 5 = P.p ^ 4 - 3 * P.q * P.p ^ 2 + P.q ^ 2 := by
        have h0 : lucasU P 0 = 0 := rfl
        have h1 : lucasU P 1 = 1 := rfl
        have h2 : lucasU P 2 = P.p := by rw [lucasU_add_two, h1, h0]; ring
        have h3 : lucasU P 3 = P.p ^ 2 - P.q := by rw [lucasU_add_two, h2, h1]; ring
        have h4 : lucasU P 4 = P.p ^ 3 - 2 * P.q * P.p := by rw [lucasU_add_two, h3, h2]; ring
        rw [lucasU_add_two, h4, h3]; ring
      have hqsq : P.q ^ 2 = 1 := by rcases hy with h | h <;> rw [h] <;> norm_num
      rw [show 2 * 2 + 1 = 5 by norm_num, hU5, hqsq] at heq hdvd_U
      set c : ℤ := P.p ^ 2 - 3 * P.q
      have hc_pos : 0 < c := by
        rcases hmain with ⟨hq', hp'⟩ | ⟨hq', hp'⟩ <;> (dsimp [c]; rw [hq']; nlinarith)
      have hc_dvd : c ∣ 2 * P.p ^ p := by
        have hfac : P.p ^ 4 - 3 * P.q * P.p ^ 2 + 1 - 1 = P.p ^ 2 * c := by dsimp [c]; ring
        rw [hfac] at hdvd_U
        exact (dvd_mul_left c (P.p ^ 2)).trans hdvd_U
      -- Show `c ∣ 12`, forcing `P.p ≤ 3`.
      have hc_le12 : c ≤ 12 := by
        -- Factor out at most one factor of 3 and at most two factors of 2.
        have hc_div : c ∣ 12 := by
          -- `v_3(c) ≤ 1` and `v_2(c) ≤ 2`, and the remaining part is coprime to `2 * P.p`.
          have hc_mod3 : ¬ (9 : ℤ) ∣ c := by
            intro h9
            have h3p : (3 : ℤ) ∣ P.p := by
              have h3p2 : (3 : ℤ) ∣ P.p ^ 2 := by
                have h3c : (3 : ℤ) ∣ c := (by norm_num : (3 : ℤ) ∣ 9).trans h9
                have : (3 : ℤ) ∣ c + 3 * P.q := dvd_add h3c (dvd_mul_right 3 P.q)
                simpa [c] using this
              exact (int_prime_of_nat (by decide : Nat.Prime 3)).dvd_of_dvd_pow h3p2
            obtain ⟨t, ht⟩ := h3p
            have h9q : (9 : ℤ) ∣ 3 * P.q := by
              have h9p : (9 : ℤ) ∣ P.p ^ 2 := ⟨t ^ 2, by rw [ht]; ring⟩
              have := dvd_sub h9p h9
              simpa [c] using this
            rcases hy with hq' | hq' <;> (rw [hq'] at h9q; omega)
          have hc_mod2 : ¬ (8 : ℤ) ∣ c := by
            intro h8
            have h2p : ¬ (2 : ℤ) ∣ P.p := by
              intro h2
              obtain ⟨t, ht⟩ := h2
              have : (2 : ℤ) ∣ 3 * P.q := by
                have h2c : (2 : ℤ) ∣ c := (by norm_num : (2 : ℤ) ∣ 8).trans h8
                have := dvd_sub (⟨2 * t ^ 2, by rw [ht]; ring⟩ : (2 : ℤ) ∣ P.p ^ 2) h2c
                simpa [c] using this
              rcases hy with hq' | hq' <;> (rw [hq'] at this; omega)
            obtain ⟨a, ha⟩ : ∃ a : ℤ, P.p = 2 * a + 1 := ⟨P.p / 2, by omega⟩
            have h8p : (8 : ℤ) ∣ P.p ^ 2 - 1 := by
              have hev : (2 : ℤ) ∣ a * (a + 1) := by
                rcases Int.even_or_odd a with ⟨b, rfl⟩ | ⟨b, rfl⟩
                · exact ⟨b * (b + b + 1), by ring⟩
                · exact ⟨(2 * b + 1) * (b + 1), by ring⟩
              obtain ⟨b, hb⟩ := hev
              exact ⟨b, by rw [ha]; linear_combination 4 * hb⟩
            have h8q : (8 : ℤ) ∣ 1 - 3 * P.q := by
              have := dvd_sub h8 h8p
              simpa [c] using this
            rcases hy with hq' | hq' <;> (rw [hq'] at h8q; omega)
          -- Factor `c` as `g * t` where `g ∣ 12` and `IsCoprime t (2 * P.p)`.
          have hcop_part : ∀ a b : ℤ, a * b = c → a ∣ 12 → ¬ (2 : ℤ) ∣ b → ¬ (3 : ℤ) ∣ b →
              c ∣ 12 := by
            intro a b hab ha12 hb2 hb3
            have hbcop_p : IsCoprime b P.p := by
              have hb3q : IsCoprime b (3 * P.q) := by
                have hb3' : IsCoprime b 3 := by
                  have h1 : b % 3 = 1 ∨ b % 3 = 2 := by omega
                  rcases h1 with h | h
                  · exact ⟨1, -(b / 3), by omega⟩
                  · exact ⟨-1, b / 3 + 1, by omega⟩
                rcases hy with hq' | hq'
                · simpa [hq'] using hb3'
                · simpa [hq'] using hb3'.neg_right
              obtain ⟨u, v, huv⟩ := hb3q
              refine ⟨u - v * a, v * P.p, ?_⟩
              have hc_eq : a * b = P.p ^ 2 - 3 * P.q := hab
              linear_combination huv - v * hc_eq
            have hbcop_2 : IsCoprime b 2 := by
              obtain ⟨k, hk⟩ : ∃ k : ℤ, b = 2 * k + 1 := ⟨b / 2, by omega⟩
              exact ⟨1, -k, by linarith⟩
            have hb_dvd : b ∣ 2 * P.p ^ p := (show b ∣ c from ⟨a, by linarith⟩).trans hc_dvd
            have hb1 : b ∣ 1 :=
              (hbcop_2.mul_right (hbcop_p.pow_right (n := p))).dvd_of_dvd_mul_left
                (by simpa [mul_assoc] using hb_dvd)
            have hab' : c = a * b := hab.symm
            rw [hab']
            simpa using mul_dvd_mul ha12 hb1
          by_cases h4c : (4 : ℤ) ∣ c
          · obtain ⟨r, hr⟩ := h4c
            have hr2 : ¬ (2 : ℤ) ∣ r := fun ⟨s, hs⟩ => hc_mod2 ⟨s, by rw [hr, hs]; ring⟩
            by_cases h3r : (3 : ℤ) ∣ r
            · obtain ⟨b, hb⟩ := h3r
              have hb3 : ¬ (3 : ℤ) ∣ b := fun ⟨s, hs⟩ =>
                hc_mod3 ⟨4 * s, by rw [hr, hb, hs]; ring⟩
              have hb2 : ¬ (2 : ℤ) ∣ b := fun h =>
                hr2 (by rw [hb]; exact dvd_mul_of_dvd_right h 3)
              exact hcop_part 12 b (by rw [hr, hb]; ring) (dvd_refl 12) hb2 hb3
            · exact hcop_part 4 r hr.symm (by norm_num) hr2 h3r
          · by_cases h2c : (2 : ℤ) ∣ c
            · obtain ⟨r, hr⟩ := h2c
              have hr2 : ¬ (2 : ℤ) ∣ r := fun ⟨s, hs⟩ => h4c ⟨s, by rw [hr, hs]; ring⟩
              by_cases h3r : (3 : ℤ) ∣ r
              · obtain ⟨b, hb⟩ := h3r
                have hb3 : ¬ (3 : ℤ) ∣ b := fun ⟨s, hs⟩ =>
                  hc_mod3 ⟨2 * s, by rw [hr, hb, hs]; ring⟩
                have hb2 : ¬ (2 : ℤ) ∣ b := fun h =>
                  hr2 (by rw [hb]; exact dvd_mul_of_dvd_right h 3)
                exact hcop_part 6 b (by rw [hr, hb]; ring) (by norm_num) hb2 hb3
              · exact hcop_part 2 r hr.symm (by norm_num) hr2 h3r
            · by_cases h3c : (3 : ℤ) ∣ c
              · obtain ⟨b, hb⟩ := h3c
                have hb3 : ¬ (3 : ℤ) ∣ b := fun ⟨s, hs⟩ => hc_mod3 ⟨s, by rw [hb, hs]; ring⟩
                have hb2 : ¬ (2 : ℤ) ∣ b := fun h =>
                  h2c (by rw [hb]; exact dvd_mul_of_dvd_right h 3)
                exact hcop_part 3 b hb.symm (by norm_num) hb2 hb3
              · exact hcop_part 1 c (one_mul c) (one_dvd 12) h2c h3c
        exact Int.le_of_dvd (by norm_num) hc_div
      -- So `(P.p, P.q) ∈ {(2, -1), (3, -1), (3, 1)}`.
      rcases hmain with ⟨hqm1, hx2'⟩ | ⟨hq1, hx3'⟩
      · have hx_cases : P.p = 2 ∨ P.p = 3 := by
          dsimp [c] at hc_le12; rw [hqm1] at hc_le12
          have hsq : P.p ^ 2 ≤ 9 := by linarith
          have hle3 : P.p ≤ 3 := by nlinarith only [hsq, hx2']
          omega
        rcases hx_cases with hx2eq | hx3eq
        · rw [hx2eq, hqm1] at hdvd_U
          norm_num at hdvd_U
          have h7 : (7 : ℤ) ∣ 2 ^ (p + 1) := by
            have h1 : (7 : ℤ) ∣ 2 * 2 ^ p := (by norm_num : (7 : ℤ) ∣ 28).trans hdvd_U
            simpa [pow_succ'] using h1
          have h72 : (7 : ℤ) ∣ 2 := (int_prime_of_nat (by decide : Nat.Prime 7)).dvd_of_dvd_pow h7
          omega
        · rw [hx3eq, hqm1] at hdvd_U
          norm_num at hdvd_U
          have h4 : (4 : ℤ) ∣ 2 * 3 ^ p := (by norm_num : (4 : ℤ) ∣ 108).trans hdvd_U
          have h2 : (2 : ℤ) ∣ 3 ^ p := by omega
          have h23 : (2 : ℤ) ∣ 3 := (int_prime_of_nat Nat.prime_two).dvd_of_dvd_pow h2
          omega
      · have hx3eq : P.p = 3 := by
          dsimp [c] at hc_le12; rw [hq1] at hc_le12; nlinarith only [hc_le12, hx3']
        rw [hx3eq, hq1] at heq
        norm_num at heq
        by_cases hq_one : q = 1
        · rw [hq_one, pow_one] at heq
          have h3p : (3 : ℤ) ^ p = 3 ^ 3 := by linarith
          have hp3 : p = 3 := by
            have hN : 3 ^ p = 3 ^ 3 := by exact_mod_cast h3p
            exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) hN
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hp3, hq_one, hx3eq, hq1⟩)))
        · -- `q ≥ 2` and `1 + 2 * 3^p = 55^q`.
          have h55 : 55 ^ q - 1 = 2 * (3 : ℤ) ^ p := by linarith
          by_cases h3q : 3 ∣ q
          · obtain ⟨r, rfl⟩ := h3q
            have h13 : (13 : ℤ) ∣ 55 ^ (3 * r) - 1 := by
              have h1 : (55 : ℤ) ^ 3 - 1 ∣ (55 ^ 3) ^ r - 1 ^ r :=
                sub_dvd_pow_sub_pow (55 ^ 3) 1 r
              rw [← pow_mul, one_pow] at h1
              exact (by norm_num : (13 : ℤ) ∣ 55 ^ 3 - 1).trans h1
            rw [h55] at h13
            have h13p := int_prime_of_nat (by decide : Nat.Prime 13)
            rcases h13p.dvd_or_dvd h13 with h13_2 | h13_3
            · omega
            · have := h13p.dvd_of_dvd_pow h13_3; omega
          · have hgeom : (∑ i ∈ Finset.range q, (55 : ℤ) ^ i) * 54 = 2 * 3 ^ p := by
              have h1 := geom_sum_mul (55 : ℤ) q
              linarith [h1, h55]
            have hp3 : 3 ≤ p := by
              by_contra hplt
              have : p = 1 ∨ p = 2 := by omega
              have h55_2 : (55 : ℤ) ^ 2 ≤ 55 ^ q :=
                pow_le_pow_right₀ (by norm_num) (by omega)
              rcases this with rfl | rfl <;> norm_num at heq <;> linarith
            have hsum_eq : ∑ i ∈ Finset.range q, (55 : ℤ) ^ i = 3 ^ (p - 3) := by
              have h3p : 2 * (3 : ℤ) ^ p = 3 ^ (p - 3) * 54 := calc
                2 * (3 : ℤ) ^ p = 2 * (3 ^ (p - 3) * 3 ^ 3) := by
                  rw [← pow_add, Nat.sub_add_cancel hp3]
                _ = 3 ^ (p - 3) * 54 := by ring
              rw [h3p] at hgeom
              exact mul_right_cancel₀ (by norm_num : (54 : ℤ) ≠ 0) hgeom
            have hsum_mod3 : ∑ i ∈ Finset.range q, (55 : ℤ) ^ i ≡ (q : ℤ) [ZMOD 3] := by
              have h55_1 : (55 : ℤ) ≡ 1 [ZMOD 3] := by decide
              calc _ ≡ ∑ _i ∈ Finset.range q, (1 : ℤ) [ZMOD 3] :=
                    int_modEq_sum (Finset.range q) fun i _ => by simpa using h55_1.pow i
                _ = (q : ℤ) := by simp
            have hp3eq : p - 3 = 0 := by
              by_contra hne
              have h3s : (3 : ℤ) ∣ ∑ i ∈ Finset.range q, (55 : ℤ) ^ i := by
                rw [hsum_eq]; exact dvd_pow_self 3 hne
              have h3q' : (3 : ℤ) ∣ (q : ℤ) :=
                Int.modEq_zero_iff_dvd.mp (hsum_mod3.symm.trans (Int.modEq_zero_iff_dvd.mpr h3s))
              exact h3q (by exact_mod_cast h3q')
            have hsum1 : ∑ i ∈ Finset.range q, (55 : ℤ) ^ i = 1 := by
              rw [hsum_eq, hp3eq, pow_zero]
            have hsum_ge : (56 : ℤ) ≤ ∑ i ∈ Finset.range q, (55 : ℤ) ^ i := by
              have hsub : {0, 1} ⊆ Finset.range q := by
                intro x hx'
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
                rw [Finset.mem_range]; omega
              have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => (55 : ℤ) ^ i)
                hsub (fun i _ _ => by positivity)
              norm_num at hle
              exact hle
            omega
  · rintro (⟨rfl, rfl, hp1, hq1⟩ | ⟨rfl, rfl, hp2, hq1⟩ | ⟨rfl, rfl, rfl, hp2, hq1⟩ |
      ⟨rfl, rfl, rfl, hp2, hq1⟩ | ⟨rfl, rfl, rfl, hp3, hq1⟩)
    · have h0 : lucasU P 0 = 0 := rfl
      have h1 : lucasU P 1 = 1 := rfl
      have hstep (r : ℕ) : lucasU P (r + 2) = lucasU P (r + 1) + lucasU P r := by
        rw [lucasU_add_two, hp1, hq1]; ring
      have h2 : lucasU P 2 = 1 := by rw [hstep 0, h1, h0]; norm_num
      have h3 : lucasU P 3 = 2 := by rw [hstep 1, h2, h1]; norm_num
      have h4 : lucasU P 4 = 3 := by rw [hstep 2, h3, h2]; norm_num
      rw [h4, hp1]; norm_num
    · rw [hU_two_one hp2 hq1, hp2]; push_cast; rw [pow_succ']; ring
    · rw [hU_two_one hp2 hq1, hp2]; norm_num
    · have h0 : lucasU P 0 = 0 := rfl
      have h1 : lucasU P 1 = 1 := rfl
      have h2 : lucasU P 2 = 2 := by rw [lucasU_add_two, h1, h0, hp2, hq1]; norm_num
      have h3 : lucasU P 3 = 5 := by rw [lucasU_add_two, h2, h1, hp2, hq1]; norm_num
      rw [h3, hp2]; norm_num
    · have h0 : lucasU P 0 = 0 := rfl
      have h1 : lucasU P 1 = 1 := rfl
      have h2 : lucasU P 2 = 3 := by rw [lucasU_add_two, h1, h0, hp3, hq1]; norm_num
      have h3 : lucasU P 3 = 8 := by rw [lucasU_add_two, h2, h1, hp3, hq1]; norm_num
      have h4 : lucasU P 4 = 21 := by rw [lucasU_add_two, h3, h2, hp3, hq1]; norm_num
      have h5 : lucasU P 5 = 55 := by rw [lucasU_add_two, h4, h3, hp3, hq1]; norm_num
      rw [h5, hp3]; norm_num

/-! ### Section 4: `weighted_power_sum_ne_lucasU_pow` -/

private theorem lucasU_step_ge_two_mul (P : LucasSequenceParams)
    (hy : (P.q = -1 ∧ 2 ≤ P.p) ∨ (P.q = 1 ∧ 3 ≤ P.p)) :
    ∀ j : ℕ, 1 ≤ j → 2 * lucasU P j ≤ lucasU P (j + 1) ∧ 1 ≤ lucasU P j := by
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hj0 : j = 0
    · subst hj0
      have h1 : lucasU P 1 = 1 := rfl
      have h2 : lucasU P 2 = P.p := by rw [lucasU_add_two]; simp [lucasU]
      simp only [Nat.zero_add, h1, h2]
      rcases hy with ⟨_, hp⟩ | ⟨_, hp⟩ <;> omega
    · obtain ⟨hstep, hpos⟩ := ih (by omega)
      have hrec := lucasU_add_two P j
      rcases hy with ⟨hq, hp⟩ | ⟨hq, hp⟩
      · rw [hq] at hrec
        have hpos1 : 1 ≤ lucasU P (j + 1) := by omega
        constructor <;> nlinarith only [hrec, hstep, hpos, hpos1, hp]
      · rw [hq] at hrec
        have hpos1 : 1 ≤ lucasU P (j + 1) := by omega
        constructor <;> nlinarith only [hrec, hstep, hpos, hpos1, hp]

private theorem weighted_sum_bounds (P : LucasSequenceParams)
    (hy : (P.q = -1 ∧ 2 ≤ P.p) ∨ (P.q = 1 ∧ 3 ≤ P.p)) {k p : ℕ} (hk : 3 ≤ k) (hp : 0 < p) :
    (k : ℤ) * lucasU P k ^ p < ∑ j ∈ Finset.Icc 1 k, (j : ℤ) * lucasU P j ^ p ∧
    ∑ j ∈ Finset.Icc 1 k, (j : ℤ) * lucasU P j ^ p < 2 * (k : ℤ) * lucasU P k ^ p := by
  have hstep := lucasU_step_ge_two_mul P hy
  have hUpos (j : ℕ) (hj : 1 ≤ j) : 1 ≤ lucasU P j := (hstep j hj).2
  have hsplit : ∑ j ∈ Finset.Icc 1 k, (j : ℤ) * lucasU P j ^ p =
      (k : ℤ) * lucasU P k ^ p + ∑ j ∈ Finset.Ico 1 k, (j : ℤ) * lucasU P j ^ p := by
    rw [← Finset.insert_right_Ico (by omega : 1 ≤ k), Finset.sum_insert (by simp)]
  constructor
  · rw [hsplit]
    have hpos_sum : 0 < ∑ j ∈ Finset.Ico 1 k, (j : ℤ) * lucasU P j ^ p := by
      refine Finset.sum_pos' (fun j hj => ?_) ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, ?_⟩
      · have := hUpos j (Finset.mem_Ico.mp hj).1; positivity
      · simp [show lucasU P 1 = 1 from rfl]
    linarith
  · rw [hsplit]
    -- Show `2^(k - j) * U_j ≤ U_k` for `1 ≤ j ≤ k`.
    have hdecay : ∀ d : ℕ, ∀ j : ℕ, 1 ≤ j → 2 ^ d * lucasU P j ≤ lucasU P (j + d) := by
      intro d
      induction d with
      | zero => intro j _; simp
      | succ d ih =>
        intro j hj
        have h1 := ih j hj
        have h2 := (hstep (j + d) (by omega)).1
        rw [show j + (d + 1) = (j + d) + 1 by omega, pow_succ']
        linarith
    have htail_lt : ∑ j ∈ Finset.Ico 1 k, (j : ℤ) * lucasU P j ^ p < (k : ℤ) * lucasU P k ^ p := by
      -- Bound each term `j * U_j^p ≤ k * U_k^p / 2^(k - j)`, i.e. multiply by `2^(k - 1)`.
      have hmul : 2 ^ (k - 1) * ∑ j ∈ Finset.Ico 1 k, (j : ℤ) * lucasU P j ^ p <
          2 ^ (k - 1) * ((k : ℤ) * lucasU P k ^ p) := by
        rw [Finset.mul_sum]
        have hterm (j : ℕ) (hj : j ∈ Finset.Ico 1 k) :
            2 ^ (k - 1) * ((j : ℤ) * lucasU P j ^ p) ≤
              2 ^ (j - 1) * ((k : ℤ) * lucasU P k ^ p) := by
          obtain ⟨hj1, hjk⟩ := Finset.mem_Ico.mp hj
          have hd := hdecay (k - j) j hj1
          rw [show j + (k - j) = k by omega] at hd
          have hpow : (2 ^ (k - j)) ^ p * lucasU P j ^ p ≤ lucasU P k ^ p := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (by have := hUpos j hj1; positivity) hd p
          have h2le : (2 : ℤ) ^ (k - j) ≤ (2 ^ (k - j)) ^ p :=
            le_self_pow₀ (one_le_pow₀ (by norm_num)) (by omega)
          have hstep2 : 2 ^ (k - j) * lucasU P j ^ p ≤ lucasU P k ^ p :=
            (mul_le_mul_of_nonneg_right h2le (pow_nonneg (by have := hUpos j hj1; omega) p)).trans
              hpow
          have h2split : (2 : ℤ) ^ (k - 1) = 2 ^ (j - 1) * 2 ^ (k - j) := by
            rw [← pow_add]; congr 1; omega
          rw [h2split]
          have hjk' : (j : ℤ) ≤ k := by exact_mod_cast hjk.le
          have h2pos : (0 : ℤ) ≤ 2 ^ (j - 1) := by positivity
          calc 2 ^ (j - 1) * 2 ^ (k - j) * ((j : ℤ) * lucasU P j ^ p)
              = 2 ^ (j - 1) * ((j : ℤ) * (2 ^ (k - j) * lucasU P j ^ p)) := by ring
            _ ≤ 2 ^ (j - 1) * ((k : ℤ) * lucasU P k ^ p) := by
                refine mul_le_mul_of_nonneg_left ?_ h2pos
                exact mul_le_mul hjk' hstep2 (by have := hUpos j hj1; positivity) (by positivity)
        have hsum_le := Finset.sum_le_sum hterm
        rw [← Finset.sum_mul] at hsum_le
        have hgeom : ∑ j ∈ Finset.Ico 1 k, (2 : ℤ) ^ (j - 1) = 2 ^ (k - 1) - 1 := by
          rw [Finset.sum_Ico_eq_sum_range]
          simp only [Nat.add_sub_cancel_left]
          have h1 := geom_sum_mul (2 : ℤ) (k - 1)
          norm_num at h1
          linarith
        rw [hgeom] at hsum_le
        have hpos_rhs : 0 < (k : ℤ) * lucasU P k ^ p := by
          have := hUpos k (by omega); positivity
        linarith
      exact lt_of_mul_lt_mul_left hmul (by positivity)
    linarith

private theorem lucasU_pow_bounds_of_neg (P : LucasSequenceParams) (hq : P.q = -1)
    (hx : 2 ≤ P.p) : ∀ j : ℕ, 1 ≤ j → P.p ^ (j - 1) ≤ lucasU P j := by
  intro j hj
  induction j using Nat.twoStepInduction with
  | zero => omega
  | one => simp [lucasU]
  | more j ih0 ih1 =>
    by_cases hj0 : j = 0
    · subst hj0
      have h2 : lucasU P 2 = P.p := by rw [lucasU_add_two]; simp [lucasU]
      simp [h2]
    · rw [lucasU_add_two, hq]
      have h0 : 0 ≤ lucasU P j := le_trans (by positivity) (ih0 (by omega))
      have h1 := ih1 (by omega)
      rw [show j + 2 - 1 = (j + 1 - 1) + 1 by omega, pow_succ']
      nlinarith only [h0, h1, hx]

private theorem lucasU_pow_bounds_of_pos (P : LucasSequenceParams) (hq : P.q = 1)
    (hx : 3 ≤ P.p) : ∀ j : ℕ, 1 ≤ j → lucasU P j ≤ P.p ^ (j - 1) := by
  intro j hj
  have hpos := fun m hm => (lucasU_step_ge_two_mul P (Or.inr ⟨hq, hx⟩) m hm).2
  induction j using Nat.twoStepInduction with
  | zero => omega
  | one => simp [lucasU]
  | more j ih0 ih1 =>
    by_cases hj0 : j = 0
    · subst hj0
      have h2 : lucasU P 2 = P.p := by rw [lucasU_add_two]; simp [lucasU]
      simp [h2]
    · rw [lucasU_add_two, hq]
      have h0 : 0 ≤ lucasU P j := by have := hpos j (by omega); omega
      have h1 := ih1 (by omega)
      rw [show j + 2 - 1 = (j + 1 - 1) + 1 by omega, pow_succ']
      nlinarith only [h0, h1, hx]

private theorem bernoulli_sub {u : ℝ} (hu1 : u ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * u ≤ (1 - u) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1 : (1 - (m : ℝ) * u) * (1 - u) ≤ (1 - u) ^ m * (1 - u) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) (sq_nonneg u)]

/-- Uniform size bound on `P.p`: either `x^2 < 3 * p * (k - 1)`, or `q * (n - 1) > p * (k - 1)`
and `(x - 1)^(q * (n - 1) - p * (k - 1)) < 6 * k`. -/
private theorem param_size_bound (P : LucasSequenceParams)
    (hy : (P.q = -1 ∧ 2 ≤ P.p) ∨ (P.q = 1 ∧ 3 ≤ P.p)) {n k p q : ℕ}
    (hn : 0 < n) (hp : 0 < p) (_hq : 0 < q) (hk : 3 ≤ k)
    (hsol : ∑ j ∈ Finset.Icc 1 k, (j : ℤ) * lucasU P j ^ p = lucasU P n ^ q) :
    P.p ^ 2 < 3 * (p : ℤ) * ((k - 1 : ℕ) : ℤ) ∨
      (p * (k - 1) < q * (n - 1) ∧
        (P.p - 1) ^ (q * (n - 1) - p * (k - 1)) < 6 * (k : ℤ)) := by
  by_cases hsmall : P.p ^ 2 < 3 * (p : ℤ) * ((k - 1 : ℕ) : ℤ)
  · exact Or.inl hsmall
  right
  have hsmall' : 3 * (p : ℤ) * ((k - 1 : ℕ) : ℤ) ≤ P.p ^ 2 := by omega
  obtain ⟨hlow, hhigh⟩ := weighted_sum_bounds P hy hk hp
  rw [hsol] at hlow hhigh
  have hlowR : (k : ℝ) * (lucasU P k : ℝ) ^ p < (lucasU P n : ℝ) ^ q := by exact_mod_cast hlow
  have hhighR : (lucasU P n : ℝ) ^ q < 2 * (k : ℝ) * (lucasU P k : ℝ) ^ p := by exact_mod_cast hhigh
  have hx1 : 1 ≤ P.p := by rcases hy with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hyabs : |P.q + 1| ≤ P.p := by
    rcases hy with ⟨hq', hp'⟩ | ⟨hq', hp'⟩ <;> (rw [hq']; norm_num; omega)
  have hD : 0 < P.p ^ 2 - 4 * P.q := by
    rcases hy with ⟨hq', hp'⟩ | ⟨hq', hp'⟩ <;> (rw [hq']; nlinarith)
  set x : ℝ := (P.p : ℝ)
  set D : ℝ := (P.p : ℝ) ^ 2 - 4 * (P.q : ℝ)
  set α : ℝ := (x + Real.sqrt D) / 2
  have hx2 : 2 ≤ x := by
    dsimp [x]; exact_mod_cast (show 2 ≤ P.p by rcases hy with ⟨_, h⟩ | ⟨_, h⟩ <;> omega)
  have hxpos : 0 < x := by linarith
  have hDpos : 0 < D := by dsimp [D]; exact_mod_cast hD
  have hs2 : Real.sqrt D ^ 2 = D := Real.sq_sqrt hDpos.le
  have hα_quad : α ^ 2 = x * α - P.q := by dsimp [α, D, x]; nlinarith [hs2]
  have hα_pos : 0 < α := by
    have : 0 ≤ Real.sqrt D := Real.sqrt_nonneg D
    dsimp [α]; linarith
  have hn2 : 2 ≤ n := by
    by_contra! hn1
    have hn' : n = 1 := by omega
    rw [hn', show lucasU P 1 = 1 from rfl, one_pow] at hlow
    have hUk : 1 ≤ lucasU P k := (lucasU_step_ge_two_mul P hy k (by omega)).2
    have hUk_pow : 1 ≤ lucasU P k ^ p := one_le_pow₀ hUk
    nlinarith only [hlow, hUk_pow, hk]
  have hm_le : 3 * ((p * (k - 1) : ℕ) : ℝ) ≤ x ^ 2 := by
    have h2 : (3 * (p : ℤ) * ((k - 1 : ℕ) : ℤ) : ℝ) ≤ (P.p ^ 2 : ℤ) := by exact_mod_cast hsmall'
    push_cast at h2 ⊢
    linarith
  have hUposR (j : ℕ) (hj : 1 ≤ j) : (0 : ℝ) ≤ lucasU P j := by
    have := (lucasU_step_ge_two_mul P hy j hj).2
    exact_mod_cast (show (0 : ℤ) ≤ lucasU P j by omega)
  rcases hy with ⟨hqm1, hx2Z⟩ | ⟨hq1, hx3Z⟩
  · -- `P.q = -1`: `x^(j-1) ≤ U_j ≤ (x + 1/x)^(j-1)`.
    have hα_gt_x : x < α := by
      have : x < Real.sqrt D := (Real.lt_sqrt hxpos.le).mpr (by
        dsimp [D, x]; rw [hqm1]; push_cast; linarith)
      dsimp [α]; linarith
    have hα_le : α ≤ x + 1 / x := by
      have h1 : α ^ 2 = x * α + 1 := by rw [hα_quad, hqm1]; push_cast; ring
      have h2 : α - x = 1 / α := by
        apply eq_div_of_mul_eq hα_pos.ne'
        linarith
      have h3 : 1 / α ≤ 1 / x := one_div_le_one_div_of_le hxpos hα_gt_x.le
      linarith
    have hU_lo (j : ℕ) (hj : 1 ≤ j) : x ^ (j - 1) ≤ lucasU P j := by
      dsimp [x]; exact_mod_cast lucasU_pow_bounds_of_neg P hqm1 hx2Z j hj
    have hU_hi (j : ℕ) (hj : 2 ≤ j) : (lucasU P j : ℝ) ≤ (x + 1 / x) ^ (j - 1) := by
      have h1 := (lucasU_lucasV_alpha_bounds P hx1 hyabs hD hj).2.1 (by omega)
      exact h1.trans (pow_le_pow_left₀ hα_pos.le hα_le _)
    -- By Bernoulli: `(1 + 1/x^2)^(p*(k-1)) ≤ 3/2 < 3`.
    set m := p * (k - 1)
    have hbern : (1 + 1 / x ^ 2) ^ m ≤ 3 := by
      set t := 1 / x ^ 2
      set u := t / (1 + t)
      have ht0 : 0 ≤ t := by positivity
      have hu0 : 0 ≤ u := by positivity
      have hu1 : u < 1 := by
        dsimp [u]
        rw [div_lt_one (by linarith)]
        linarith
      have h1u : 1 + t = (1 - u)⁻¹ := by
        dsimp [u]; field_simp [show 1 + t ≠ 0 by linarith]; ring
      have hmu : (m : ℝ) * u ≤ 1 / 3 := by
        have hmt : (m : ℝ) * t ≤ 1 / 3 := by
          dsimp [t]
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith [hm_le]
        have hut : u ≤ t := div_le_self ht0 (by linarith)
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith only [hmt, hut, hm0]
      have hpow : 1 - (m : ℝ) * u ≤ (1 - u) ^ m := bernoulli_sub hu1.le m
      rw [h1u, inv_pow]
      have hpos_den : 0 < (1 - u) ^ m := pow_pos (by linarith) m
      rw [inv_le_iff_one_le_mul₀ hpos_den]
      linarith
    have hpk_lt : p * (k - 1) < q * (n - 1) := by
      by_contra! hle
      have h1 : (lucasU P n : ℝ) ^ q ≤ (x + 1 / x) ^ m := by
        calc (lucasU P n : ℝ) ^ q
            ≤ ((x + 1 / x) ^ (n - 1)) ^ q := pow_le_pow_left₀ (hUposR n hn) (hU_hi n hn2) q
          _ = (x + 1 / x) ^ (q * (n - 1)) := by rw [← pow_mul, Nat.mul_comm]
          _ ≤ (x + 1 / x) ^ m := pow_le_pow_right₀ (by linarith [show 0 < 1 / x by positivity]) hle
      have h2 : (x + 1 / x) ^ m = x ^ m * (1 + 1 / x ^ 2) ^ m := by
        rw [← mul_pow]; congr 1; field_simp
      have h3 : (k : ℝ) * x ^ m ≤ (k : ℝ) * (lucasU P k : ℝ) ^ p := by
        have hUk := pow_le_pow_left₀ (by positivity) (hU_lo k (by omega)) p
        rw [← pow_mul, Nat.mul_comm] at hUk
        exact mul_le_mul_of_nonneg_left hUk (Nat.cast_nonneg k)
      have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
      have hxm : 0 < x ^ m := pow_pos hxpos m
      nlinarith [hlowR, h1, h2, h3, hbern, hk3, hxm]
    refine ⟨hpk_lt, ?_⟩
    set d := q * (n - 1) - m
    have h1 : x ^ d * x ^ m ≤ (lucasU P n : ℝ) ^ q := by
      rw [← pow_add, show d + m = q * (n - 1) by omega, Nat.mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (hU_lo n hn) q
    have h2 : (lucasU P k : ℝ) ^ p ≤ x ^ m * (1 + 1 / x ^ 2) ^ m := by
      have hUk := pow_le_pow_left₀ (hUposR k (by omega)) (hU_hi k (by omega)) p
      rw [← pow_mul, Nat.mul_comm] at hUk
      have heq : (x + 1 / x) ^ m = x ^ m * (1 + 1 / x ^ 2) ^ m := by
        rw [← mul_pow]; congr 1; field_simp
      linarith
    have hxd : x ^ d < 6 * (k : ℝ) := by
      have hxm : 0 < x ^ m := pow_pos hxpos m
      have hcomb : x ^ d * x ^ m < 6 * (k : ℝ) * x ^ m := by
        have h2k : 2 * (k : ℝ) * (lucasU P k : ℝ) ^ p ≤ 6 * (k : ℝ) * x ^ m := by
          have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          have h2' : (lucasU P k : ℝ) ^ p ≤ 3 * x ^ m := by nlinarith only [h2, hbern, hxm]
          nlinarith only [h2', hk0]
        linarith only [h1, hhighR, h2k]
      nlinarith only [hcomb, hxm]
    have hx1_lt : (x - 1) ^ d < 6 * (k : ℝ) :=
      (pow_le_pow_left₀ (by linarith) (by linarith : x - 1 ≤ x) d).trans_lt hxd
    have hZ : (((P.p - 1 : ℤ) ^ d : ℤ) : ℝ) < ((6 * (k : ℤ) : ℤ) : ℝ) := by
      push_cast; exact hx1_lt
    exact_mod_cast hZ
  · -- `P.q = 1`: `(x - 2/x)^(j-1) ≤ U_j ≤ x^(j-1)`.
    have hx3 : 3 ≤ x := by dsimp [x]; exact_mod_cast hx3Z
    have hα_ge : x - 2 / x ≤ α := by
      have hs : x - 4 / x ≤ Real.sqrt D := by
        apply Real.le_sqrt_of_sq_le
        dsimp [D]
        rw [hq1]; push_cast
        have hsq : (x - 4 / x) ^ 2 = x ^ 2 - 8 + 16 / x ^ 2 := by field_simp; ring
        rw [hsq]
        have h16 : 16 / x ^ 2 ≤ 4 := by
          rw [div_le_iff₀ (by positivity)]; nlinarith only [hx3]
        dsimp [x]; linarith only [h16]
      have hdiv : 2 / x = (4 / x) / 2 := by ring
      dsimp [α]; linarith only [hs, hdiv]
    have hU_hi (j : ℕ) (hj : 1 ≤ j) : (lucasU P j : ℝ) ≤ x ^ (j - 1) := by
      dsimp [x]; exact_mod_cast lucasU_pow_bounds_of_pos P hq1 hx3Z j hj
    have hU_lo (j : ℕ) (hj : 2 ≤ j) : (x - 2 / x) ^ (j - 1) ≤ lucasU P j := by
      have h1 := (lucasU_lucasV_alpha_bounds P hx1 hyabs hD hj).1
      have h2 : x - 2 / x ≤ x := sub_le_self x (by positivity)
      have h3 : (x - 2 / x) ^ (j - 1) = (x - 2 / x) * (x - 2 / x) ^ (j - 2) := by
        rw [← pow_succ', show j - 2 + 1 = j - 1 by omega]
      have h4 : 0 ≤ x - 2 / x := by
        have : 2 / x ≤ 1 := (div_le_one hxpos).mpr (by linarith)
        linarith
      rw [h3]
      calc (x - 2 / x) * (x - 2 / x) ^ (j - 2)
          ≤ x * α ^ (j - 2) := mul_le_mul h2 (pow_le_pow_left₀ h4 hα_ge _) (by positivity) hxpos.le
        _ ≤ lucasU P j := h1
    set m := p * (k - 1)
    have hbern : 1 / 3 ≤ (1 - 2 / x ^ 2) ^ m := by
      have h2x0 : 0 ≤ 2 / x ^ 2 := by positivity
      have h2x1 : 2 / x ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith only [hx3]
      have h1 : 1 - (m : ℝ) * (2 / x ^ 2) ≤ (1 - 2 / x ^ 2) ^ m := bernoulli_sub h2x1 m
      have h2 : (m : ℝ) * (2 / x ^ 2) ≤ 2 / 3 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith only [hm_le]
      linarith only [h1, h2]
    have hx2x : x - 2 / x = x * (1 - 2 / x ^ 2) := by field_simp
    have hpk_lt : p * (k - 1) < q * (n - 1) := by
      by_contra! hle
      have h1 : (lucasU P n : ℝ) ^ q ≤ x ^ m := by
        calc (lucasU P n : ℝ) ^ q
            ≤ (x ^ (n - 1)) ^ q := pow_le_pow_left₀ (hUposR n hn) (hU_hi n hn) q
          _ = x ^ (q * (n - 1)) := by rw [← pow_mul, Nat.mul_comm]
          _ ≤ x ^ m := pow_le_pow_right₀ (by linarith) hle
      have h2 : (k : ℝ) * (1 / 3 * x ^ m) ≤ (k : ℝ) * (lucasU P k : ℝ) ^ p := by
        have hx2x0 : 0 ≤ x - 2 / x := by
          have : 2 / x ≤ 1 := (div_le_one hxpos).mpr (by linarith)
          linarith
        have hUk := pow_le_pow_left₀ (pow_nonneg hx2x0 _) (hU_lo k (by omega)) p
        rw [← pow_mul, Nat.mul_comm, hx2x, mul_pow] at hUk
        have hxm : 0 ≤ x ^ m := pow_nonneg hxpos.le m
        have : 1 / 3 * x ^ m ≤ (lucasU P k : ℝ) ^ p := by nlinarith only [hUk, hbern, hxm]
        exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg k)
      have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
      have hxm : 0 < x ^ m := pow_pos hxpos m
      nlinarith only [hlowR, h1, h2, hk3, hxm]
    refine ⟨hpk_lt, ?_⟩
    set d := q * (n - 1) - m
    have h4 : 0 ≤ x - 2 / x := by
      have : 2 / x ≤ 1 := (div_le_one hxpos).mpr (by linarith)
      linarith
    have h1 : (x - 2 / x) ^ d * (1 / 3 * x ^ m) ≤ (lucasU P n : ℝ) ^ q := by
      have hUn := pow_le_pow_left₀ (pow_nonneg h4 _) (hU_lo n hn2) q
      rw [← pow_mul, Nat.mul_comm, show q * (n - 1) = d + m by omega, pow_add] at hUn
      have hm_eq : (x - 2 / x) ^ m = x ^ m * (1 - 2 / x ^ 2) ^ m := by rw [hx2x, mul_pow]
      rw [hm_eq] at hUn
      have hxm : 0 ≤ x ^ m := pow_nonneg hxpos.le m
      have hxd : 0 ≤ (x - 2 / x) ^ d := pow_nonneg h4 d
      have h3 : 1 / 3 * x ^ m ≤ x ^ m * (1 - 2 / x ^ 2) ^ m := by nlinarith only [hbern, hxm]
      nlinarith only [hUn, h3, hxd]
    have h2 : (lucasU P k : ℝ) ^ p ≤ x ^ m := by
      have hUk := pow_le_pow_left₀ (hUposR k (by omega)) (hU_hi k (by omega)) p
      rwa [← pow_mul, Nat.mul_comm] at hUk
    have hxd : (x - 2 / x) ^ d < 6 * (k : ℝ) := by
      have hxm : 0 < x ^ m := pow_pos hxpos m
      have hcomb : (x - 2 / x) ^ d * (1 / 3 * x ^ m) < 2 * (k : ℝ) * x ^ m := by
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith only [h1, hhighR, h2, hk0]
      nlinarith only [hcomb, hxm]
    have hx1_le : x - 1 ≤ x - 2 / x := by
      have : 2 / x ≤ 1 := (div_le_one hxpos).mpr (by linarith)
      linarith
    have hx1_lt : (x - 1) ^ d < 6 * (k : ℝ) :=
      (pow_le_pow_left₀ (by linarith) hx1_le d).trans_lt hxd
    have hZ : (((P.p - 1 : ℤ) ^ d : ℤ) : ℝ) < ((6 * (k : ℤ) : ℤ) : ℝ) := by
      push_cast; exact hx1_lt
    exact_mod_cast hZ

/-! ### Section 4b: Quadratic norm bound (`k ≤ 36 ∨ (p < q ∧ 35 ≤ k ∧ n ≤ 2 * q + 5)`) -/

private def InZAlpha (α β x y : ℝ) : Prop :=
  ∃ c d : ℤ, x = c * α + d ∧ y = c * β + d

private theorem inZAlpha_int (α β : ℝ) (z : ℤ) : InZAlpha α β z z :=
  ⟨0, z, by simp, by simp⟩

private theorem inZAlpha_root (α β : ℝ) : InZAlpha α β α β :=
  ⟨1, 0, by simp, by simp⟩

private theorem inZAlpha_add {α β x₁ y₁ x₂ y₂ : ℝ}
    (h₁ : InZAlpha α β x₁ y₁) (h₂ : InZAlpha α β x₂ y₂) :
    InZAlpha α β (x₁ + x₂) (y₁ + y₂) := by
  rcases h₁ with ⟨c₁, d₁, hx₁, hy₁⟩
  rcases h₂ with ⟨c₂, d₂, hx₂, hy₂⟩
  refine ⟨c₁ + c₂, d₁ + d₂, ?_, ?_⟩ <;> push_cast <;> linarith

private theorem inZAlpha_sub {α β x₁ y₁ x₂ y₂ : ℝ}
    (h₁ : InZAlpha α β x₁ y₁) (h₂ : InZAlpha α β x₂ y₂) :
    InZAlpha α β (x₁ - x₂) (y₁ - y₂) := by
  rcases h₁ with ⟨c₁, d₁, hx₁, hy₁⟩
  rcases h₂ with ⟨c₂, d₂, hx₂, hy₂⟩
  refine ⟨c₁ - c₂, d₁ - d₂, ?_, ?_⟩ <;> push_cast <;> linarith

private theorem inZAlpha_mul {P : LucasSequenceParams} {α β x₁ y₁ x₂ y₂ : ℝ}
    (hα : α ^ 2 = P.p * α - P.q) (hβ : β ^ 2 = P.p * β - P.q)
    (h₁ : InZAlpha α β x₁ y₁) (h₂ : InZAlpha α β x₂ y₂) :
    InZAlpha α β (x₁ * x₂) (y₁ * y₂) := by
  rcases h₁ with ⟨c₁, d₁, hx₁, hy₁⟩
  rcases h₂ with ⟨c₂, d₂, hx₂, hy₂⟩
  refine ⟨c₁ * c₂ * P.p + c₁ * d₂ + d₁ * c₂, d₁ * d₂ - c₁ * c₂ * P.q, ?_, ?_⟩
  · rw [hx₁, hx₂]; push_cast; linear_combination (c₁ : ℝ) * (c₂ : ℝ) * hα
  · rw [hy₁, hy₂]; push_cast; linear_combination (c₁ : ℝ) * (c₂ : ℝ) * hβ

private theorem inZAlpha_pow {P : LucasSequenceParams} {α β x y : ℝ}
    (hα : α ^ 2 = P.p * α - P.q) (hβ : β ^ 2 = P.p * β - P.q)
    (h : InZAlpha α β x y) (m : ℕ) : InZAlpha α β (x ^ m) (y ^ m) := by
  induction m with
  | zero => simpa using inZAlpha_int α β 1
  | succ m ih => rw [pow_succ, pow_succ]; exact inZAlpha_mul hα hβ ih h

private theorem inZAlpha_prod_int {P : LucasSequenceParams} {α β x y : ℝ}
    (hsum : α + β = P.p) (hprod : α * β = P.q) (h : InZAlpha α β x y) :
    ∃ z : ℤ, (z : ℝ) = x * y := by
  rcases h with ⟨c, d, hx, hy⟩
  refine ⟨c ^ 2 * P.q + c * d * P.p + d ^ 2, ?_⟩
  rw [hx, hy]; push_cast
  linear_combination -(c : ℝ) ^ 2 * hprod - (c : ℝ) * (d : ℝ) * hsum

private theorem sqrt_discr_irrational (P : LucasSequenceParams)
    (hy : (P.q = -1 ∧ 2 ≤ P.p) ∨ (P.q = 1 ∧ 3 ≤ P.p)) :
    ¬ ∃ a b : ℤ, b ≠ 0 ∧ (a : ℝ) = (b : ℝ) * Real.sqrt ((P.p : ℝ) ^ 2 - 4 * P.q) := by
  rintro ⟨a, b, hb, hab⟩
  set D : ℤ := P.p ^ 2 - 4 * P.q
  have hDpos : 0 < D := by rcases hy with ⟨hq, hp⟩ | ⟨hq, hp⟩ <;> (dsimp [D]; rw [hq]; nlinarith)
  have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDpos
  have hsqR : (a : ℝ) ^ 2 = (b : ℝ) ^ 2 * (D : ℝ) := by
    have h1 := congrArg (· ^ 2) hab
    have hs2 : Real.sqrt (D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt hDposR.le
    have hDcast : (D : ℝ) = (P.p : ℝ) ^ 2 - 4 * P.q := by dsimp [D]; push_cast; ring
    rw [← hDcast] at h1
    rw [mul_pow, hs2] at h1
    exact h1
  have hsqZ : a ^ 2 = b ^ 2 * D := by exact_mod_cast hsqR
  -- Reduce to `t^2 = D` for an integer `t` (using `b^2 ∣ a^2` → `b ∣ a`).
  have hb_dvd_a : b ∣ a := by
    have h1 : b ^ 2 ∣ a ^ 2 := ⟨D, hsqZ⟩
    exact Int.pow_dvd_pow_iff (by norm_num : 2 ≠ 0) |>.mp h1
  obtain ⟨t, rfl⟩ := hb_dvd_a
  have ht2 : t ^ 2 = D := by
    have hmul : b ^ 2 * t ^ 2 = b ^ 2 * D := by linear_combination hsqZ
    exact mul_left_cancel₀ (pow_ne_zero 2 hb) hmul
  set u : ℤ := |t|
  have hu0 : 0 ≤ u := abs_nonneg t
  have hu2 : u ^ 2 = D := by dsimp [u]; rw [sq_abs]; exact ht2
  rcases hy with ⟨hq, hp⟩ | ⟨hq, hp⟩
  · dsimp [D] at hu2; rw [hq] at hu2
    have hlo : P.p < u := by nlinarith only [hu2, hp, hu0]
    have hhi : u < P.p + 2 := by nlinarith only [hu2, hp, hu0]
    have heq : u = P.p + 1 := by omega
    rw [heq] at hu2
    have : 2 * P.p + 1 = 4 := by nlinarith only [hu2]
    omega
  · dsimp [D] at hu2; rw [hq] at hu2
    have hlo : P.p - 2 < u := by nlinarith only [hu2, hp, hu0]
    have hhi : u < P.p := by nlinarith only [hu2, hp, hu0]
    have heq : u = P.p - 1 := by omega
    rw [heq] at hu2
    have : 2 * P.p - 1 = 4 := by nlinarith only [hu2]
    omega

private theorem norm_eq_zero_q_pow_one_contra (P : LucasSequenceParams)
    (hy : (P.q = -1 ∧ 2 ≤ P.p) ∨ (P.q = 1 ∧ 3 ≤ P.p)) {p q k : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hk : 3 ≤ k) (hneg_odd : ¬ (P.q = -1 ∧ Odd p))
    (hDint : 0 < P.p ^ 2 - 4 * P.q)
    (habs_mul : |((P.p : ℝ) ^ 2 - 4 * P.q) ^ (q - p) *
        (((lucasV P p : ℝ) - 2) * ((k : ℝ) ^ 2 + k) - 1)| =
      |((P.p : ℝ) ^ 2 - 4 * P.q) ^ (p - q) * ((lucasV P p : ℝ) - 2) ^ 2|) : False := by
  set D : ℝ := (P.p : ℝ) ^ 2 - 4 * P.q
  set DZ : ℤ := P.p ^ 2 - 4 * P.q
  set u : ℕ := q - p
  set v : ℕ := p - q
  have hDZ_eq : (DZ : ℝ) = D := by dsimp [DZ, D]; push_cast; ring
  set W : ℤ := lucasV P p - 2
  have hWpos : 1 ≤ W := by
    dsimp [W]
    rcases hy with ⟨hqm1, hx2⟩ | ⟨hq1, hx3⟩
    · have hpeven : Even p := Nat.not_odd_iff_even.mp fun ho => hneg_odd ⟨hqm1, ho⟩
      have hp2 : 2 ≤ p := by obtain ⟨r, rfl⟩ := hpeven; omega
      have hge3 := lucasV_neg_one_ge_three_of_two_le P hqm1 (by omega) p hp2
      omega
    · by_cases hp1 : p = 1
      · rw [hp1, show lucasV P 1 = P.p from rfl]; omega
      · have hVge := (lucasU_lucasV_alpha_bounds P (by omega)
          (by rw [hq1]; norm_num; omega) hDint (by omega : 2 ≤ p)).2.2.2.2 (by omega)
        have hα2 : (2 : ℝ) < ((P.p : ℝ) + Real.sqrt D) / 2 := by
          have hx3R : (3 : ℝ) ≤ P.p := by exact_mod_cast hx3
          have hs2' : 2 < Real.sqrt D := (Real.lt_sqrt (by norm_num)).mpr (by
            dsimp [D]; rw [hq1]; push_cast; nlinarith only [hx3R])
          linarith only [hx3R, hs2']
        have h4 : (4 : ℝ) ≤ lucasV P p := by
          calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ (((P.p : ℝ) + Real.sqrt D) / 2) ^ 2 := pow_le_pow_left₀ (by norm_num) hα2.le 2
          _ ≤ (((P.p : ℝ) + Real.sqrt D) / 2) ^ p :=
              pow_le_pow_right₀ (by linarith only [hα2]) (by omega)
          _ ≤ lucasV P p := hVge.1
        have h4Z : (4 : ℤ) ≤ lucasV P p := by exact_mod_cast h4
        omega
  have hk3 : (3 : ℤ) ≤ k := by exact_mod_cast hk
  have hposL : 0 < DZ ^ u * (W * ((k : ℤ) ^ 2 + k) - 1) := by
    have : 0 < W * ((k : ℤ) ^ 2 + k) - 1 := by nlinarith only [hWpos, hk3]
    exact mul_pos (pow_pos hDint u) this
  have hposR : 0 < DZ ^ v * W ^ 2 := mul_pos (pow_pos hDint v) (by positivity)
  have hZeq : DZ ^ u * (W * ((k : ℤ) ^ 2 + k) - 1) = DZ ^ v * W ^ 2 := by
    have hWcast : (W : ℝ) = (lucasV P p : ℝ) - 2 := by dsimp [W]; push_cast; ring
    have hLcast : ((DZ ^ u * (W * ((k : ℤ) ^ 2 + k) - 1) : ℤ) : ℝ) =
        D ^ u * (((lucasV P p : ℝ) - 2) * ((k : ℝ) ^ 2 + k) - 1) := by
      push_cast; rw [hDZ_eq, hWcast]
    have hRcast : ((DZ ^ v * W ^ 2 : ℤ) : ℝ) = D ^ v * ((lucasV P p : ℝ) - 2) ^ 2 := by
      push_cast; rw [hDZ_eq, hWcast]
    have hLpos : 0 < D ^ u * (((lucasV P p : ℝ) - 2) * ((k : ℝ) ^ 2 + k) - 1) := by
      rw [← hLcast]; exact_mod_cast hposL
    have hRpos : 0 < D ^ v * ((lucasV P p : ℝ) - 2) ^ 2 := by
      rw [← hRcast]; exact_mod_cast hposR
    rw [abs_of_pos hLpos, abs_of_pos hRpos, ← hLcast, ← hRcast] at habs_mul
    exact_mod_cast habs_mul
  by_cases hpq : q ≤ p
  · have hu0 : u = 0 := by dsimp [u]; omega
    rw [hu0, pow_zero, one_mul] at hZeq
    have hW1 : W ∣ 1 := ⟨(k : ℤ) ^ 2 + k - DZ ^ v * W, by
      have h1 : W * ((k : ℤ) ^ 2 + k - DZ ^ v * W) = W * ((k : ℤ) ^ 2 + k) - DZ ^ v * W ^ 2 := by
        ring
      linarith only [h1, hZeq]⟩
    have hWeq1 : W = 1 := by have := Int.le_of_dvd (by norm_num) hW1; omega
    have hp1 : p = 1 := by
      by_contra hpne
      rcases hy with ⟨hqm1, hx2⟩ | ⟨hq1, hx3⟩
      · have hV2 : lucasV P 2 = P.p ^ 2 + 2 := by
          change P.p * lucasV P 1 - P.q * lucasV P 0 = _
          simp [lucasV, hqm1]; ring
        have hge6 : 6 ≤ lucasV P p := by
          by_cases hp2 : p = 2
          · rw [hp2, hV2]; nlinarith only [hx2]
          · have hp3 : 3 ≤ p := by omega
            have hpow := lucasV_neg_one_ge_pow P hqm1 (by omega) p (by omega)
            have h8 : 8 ≤ P.p ^ p := by
              calc (8 : ℤ) = 2 ^ 3 := by norm_num
              _ ≤ P.p ^ 3 := pow_le_pow_left₀ (by norm_num) hx2 3
              _ ≤ P.p ^ p := pow_le_pow_right₀ (by omega) hp3
            omega
        omega
      · have hVge := (lucasU_lucasV_alpha_bounds P (by omega)
          (by rw [hq1]; norm_num; omega) hDint (by omega : 2 ≤ p)).2.2.2.2 (by omega)
        have hα2 : (2 : ℝ) < ((P.p : ℝ) + Real.sqrt D) / 2 := by
          have hx3R : (3 : ℝ) ≤ P.p := by exact_mod_cast hx3
          have hs2' : 2 < Real.sqrt D := (Real.lt_sqrt (by norm_num)).mpr (by
            dsimp [D]; rw [hq1]; push_cast; nlinarith only [hx3R])
          linarith only [hx3R, hs2']
        have h4 : (4 : ℝ) ≤ lucasV P p := by
          calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ (((P.p : ℝ) + Real.sqrt D) / 2) ^ 2 := pow_le_pow_left₀ (by norm_num) hα2.le 2
          _ ≤ (((P.p : ℝ) + Real.sqrt D) / 2) ^ p :=
              pow_le_pow_right₀ (by linarith only [hα2]) (by omega)
          _ ≤ lucasV P p := hVge.1
        have h4Z : (4 : ℤ) ≤ lucasV P p := by exact_mod_cast h4
        omega
    have hv0 : v = 0 := by dsimp [v]; omega
    rw [hv0, pow_zero, hWeq1] at hZeq
    nlinarith only [hZeq, hk3]
  · have hv0 : v = 0 := by dsimp [v]; omega
    rw [hv0, pow_zero, one_mul] at hZeq
    have hWdvd : W ∣ DZ ^ u := ⟨DZ ^ u * ((k : ℤ) ^ 2 + k) - W, by
      have h1 : W * (DZ ^ u * ((k : ℤ) ^ 2 + k) - W) =
          DZ ^ u * (W * ((k : ℤ) ^ 2 + k)) - W ^ 2 := by ring
      linarith only [h1, hZeq]⟩
    have hWle : W ≤ DZ ^ u := Int.le_of_dvd (pow_pos hDint u) hWdvd
    have hk3Z : (3 : ℤ) ≤ k := by exact_mod_cast hk3
    have hk12 : (12 : ℤ) ≤ (k : ℤ) ^ 2 + k := by nlinarith only [hk3Z]
    have h11 : 11 * W ≤ W * ((k : ℤ) ^ 2 + k) - 1 := by nlinarith only [hWpos, hk12]
    have hposDu : 0 < DZ ^ u := pow_pos hDint u
    have h11Du : 11 * DZ ^ u * W ≤ W ^ 2 := by nlinarith only [hZeq, h11, hposDu]
    have hWge : 11 * DZ ^ u ≤ W := by nlinarith only [h11Du, hWpos]
    linarith only [hWle, hWge, hposDu]

private theorem norm_ge_one_of_weighted_power_sum (P : LucasSequenceParams)
    (hy : (P.q = -1 ∧ 2 ≤ P.p) ∨ (P.q = 1 ∧ 3 ≤ P.p)) {n k p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hk : 3 ≤ k) :
    let D : ℝ := (P.p : ℝ) ^ 2 - 4 * P.q
    let s : ℝ := Real.sqrt D
    let α : ℝ := (P.p + s) / 2
    let β : ℝ := (P.p - s) / 2
    let M : ℕ := min (p * (k + 1)) (q * n)
    let a : ℕ := p * (k + 1) - M
    let b : ℕ := q * n - M
    let u : ℕ := q - p
    let v : ℕ := p - q
    let ξ : ℝ := s ^ u * ((k : ℝ) * α ^ p - (k + 1)) * α ^ a - s ^ v * (α ^ p - 1) ^ 2 * α ^ b
    let ξbar : ℝ :=
      (-s) ^ u * ((k : ℝ) * β ^ p - (k + 1)) * β ^ a - (-s) ^ v * (β ^ p - 1) ^ 2 * β ^ b
    1 ≤ |ξ| * |ξbar| := by
  intro D s α β M a b u v ξ ξbar
  have hDint : 0 < P.p ^ 2 - 4 * P.q := by
    rcases hy with ⟨hq', hp'⟩ | ⟨hq', hp'⟩ <;> (rw [hq']; nlinarith)
  have hDpos : 0 < D := by dsimp [D]; exact_mod_cast hDint
  have hs2 : s ^ 2 = D := Real.sq_sqrt hDpos.le
  have hspos : 0 < s := Real.sqrt_pos.mpr hDpos
  have hsum : α + β = P.p := by dsimp [α, β]; ring
  have hprod : α * β = P.q := by dsimp [α, β, D]; nlinarith [hs2]
  have hdiff : α - β = s := by dsimp [α, β]; ring
  have hα2 : α ^ 2 = P.p * α - P.q := by linear_combination α * hsum - hprod
  have hβ2 : β ^ 2 = P.p * β - P.q := by linear_combination β * hsum - hprod
  have hs_in : InZAlpha α β s (-s) :=
    ⟨2, -P.p, by push_cast; dsimp [α]; ring, by push_cast; dsimp [β]; ring⟩
  have hξ_in : InZAlpha α β ξ ξbar := by
    have hαp := inZAlpha_pow hα2 hβ2 (inZAlpha_root α β) p
    have hαa := inZAlpha_pow hα2 hβ2 (inZAlpha_root α β) a
    have hαb := inZAlpha_pow hα2 hβ2 (inZAlpha_root α β) b
    have hsu := inZAlpha_pow hα2 hβ2 hs_in u
    have hsv := inZAlpha_pow hα2 hβ2 hs_in v
    have h1 := inZAlpha_sub (inZAlpha_mul hα2 hβ2 (inZAlpha_int α β k) hαp)
      (inZAlpha_int α β (k + 1))
    have h2 := inZAlpha_pow hα2 hβ2 (inZAlpha_sub hαp (inZAlpha_int α β 1)) 2
    have hL := inZAlpha_mul hα2 hβ2 (inZAlpha_mul hα2 hβ2 hsu (by simpa using h1)) hαa
    have hR := inZAlpha_mul hα2 hβ2 (inZAlpha_mul hα2 hβ2 hsv (by simpa using h2)) hαb
    exact inZAlpha_sub hL hR
  obtain ⟨z, hz⟩ := inZAlpha_prod_int hsum hprod hξ_in
  have hz_ne : z ≠ 0 := by
    intro hz0
    rw [hz0, Int.cast_zero] at hz
    have hzero : ξ = 0 ∨ ξbar = 0 := mul_eq_zero.mp hz.symm
    -- By irrationality of `s`, `ξ = 0 ↔ ξbar = 0`, so BOTH vanish!
    have hboth : ξ = 0 ∧ ξbar = 0 := by
      rcases hξ_in with ⟨c, d, hx, hy'⟩
      have hc0 : c = 0 := by
        by_contra hcne
        have hirr := sqrt_discr_irrational P hy
        rcases hzero with h0 | h0
        · apply hirr
          refine ⟨-(c * P.p + 2 * d), c, hcne, ?_⟩
          push_cast; dsimp [α, s, D] at hx; linarith
        · apply hirr
          refine ⟨c * P.p + 2 * d, c, hcne, ?_⟩
          push_cast; dsimp [β, s, D] at hy'; linarith
      rw [hc0, Int.cast_zero, zero_mul, zero_add] at hx hy'
      rcases hzero with h0 | h0 <;> exact ⟨by linarith, by linarith⟩
    -- Multiply `ξ = 0` and `ξbar = 0` to obtain a norm identity in `ℤ`.
    have hL : s ^ u * ((k : ℝ) * α ^ p - (k + 1)) * α ^ a = s ^ v * (α ^ p - 1) ^ 2 * α ^ b :=
      sub_eq_zero.mp hboth.1
    have hR : (-s) ^ u * ((k : ℝ) * β ^ p - (k + 1)) * β ^ a =
        (-s) ^ v * (β ^ p - 1) ^ 2 * β ^ b := sub_eq_zero.mp hboth.2
    have hmul := congrArg₂ (· * ·) hL hR
    have hne : α ≠ β := sub_ne_zero.mp (hdiff.symm ▸ hspos.ne')
    have hVp : α ^ p + β ^ p = lucasV P p :=
      ((lucas_binet_formulas_of_field P α β hsum hprod).1 hne p).2.symm
    have hqp : α ^ p * β ^ p = (P.q : ℝ) ^ p := by rw [← mul_pow, hprod]
    have habs_mul : |D ^ u * (((k : ℝ) * α ^ p - (k + 1)) * ((k : ℝ) * β ^ p - (k + 1)))| =
        |D ^ v * ((α ^ p - 1) * (β ^ p - 1)) ^ 2| := by
      have h1 := congrArg abs hmul
      have hss (m : ℕ) : |s ^ m * (-s) ^ m| = D ^ m := by
        rw [← mul_pow, abs_pow, abs_mul, abs_neg, abs_of_pos hspos, ← sq, hs2]
      have hqa (m : ℕ) : |α ^ m * β ^ m| = 1 := by
        rw [← mul_pow, hprod, abs_pow]
        rcases hy with ⟨hq', _⟩ | ⟨hq', _⟩ <;> simp [hq']
      have hLHS : |s ^ u * ((k : ℝ) * α ^ p - (k + 1)) * α ^ a *
          ((-s) ^ u * ((k : ℝ) * β ^ p - (k + 1)) * β ^ a)| =
          |D ^ u * (((k : ℝ) * α ^ p - (k + 1)) * ((k : ℝ) * β ^ p - (k + 1)))| := by
        have hre : s ^ u * ((k : ℝ) * α ^ p - (k + 1)) * α ^ a *
            ((-s) ^ u * ((k : ℝ) * β ^ p - (k + 1)) * β ^ a) =
            (s ^ u * (-s) ^ u) * (((k : ℝ) * α ^ p - (k + 1)) * ((k : ℝ) * β ^ p - (k + 1))) *
              (α ^ a * β ^ a) := by ring
        rw [hre, abs_mul, abs_mul, hss u, hqa a, mul_one,
          abs_mul (D ^ u), abs_of_pos (pow_pos hDpos u)]
      have hRHS : |s ^ v * (α ^ p - 1) ^ 2 * α ^ b *
          ((-s) ^ v * (β ^ p - 1) ^ 2 * β ^ b)| =
          |D ^ v * ((α ^ p - 1) * (β ^ p - 1)) ^ 2| := by
        have hre : s ^ v * (α ^ p - 1) ^ 2 * α ^ b *
            ((-s) ^ v * (β ^ p - 1) ^ 2 * β ^ b) =
            (s ^ v * (-s) ^ v) * ((α ^ p - 1) * (β ^ p - 1)) ^ 2 * (α ^ b * β ^ b) := by ring
        rw [hre, abs_mul, abs_mul, hss v, hqa b, mul_one,
          abs_mul (D ^ v), abs_of_pos (pow_pos hDpos v)]
      rw [hLHS, hRHS] at h1
      exact h1
    -- Split on `P.q = -1 ∧ Odd p` vs `P.q ^ p = 1`.
    by_cases hneg_odd : P.q = -1 ∧ Odd p
    · rcases hneg_odd with ⟨hqm1, hpodd⟩
      have hqp_eq : (P.q : ℝ) ^ p = -1 := by rw [hqm1]; push_cast; exact hpodd.neg_one_pow
      have hfac1 : ((k : ℝ) * α ^ p - (k + 1)) * ((k : ℝ) * β ^ p - (k + 1)) =
          -((lucasV P p : ℝ) * k ^ 2 + ((lucasV P p : ℝ) - 2) * k - 1) := by
        linear_combination (k : ℝ) ^ 2 * hqp - (k : ℝ) * ((k : ℝ) + 1) * hVp +
          (k : ℝ) ^ 2 * hqp_eq
      have hfac2 : (α ^ p - 1) * (β ^ p - 1) = -(lucasV P p : ℝ) := by
        linear_combination hqp - hVp + hqp_eq
      rw [hfac1, hfac2, neg_sq, mul_neg, abs_neg] at habs_mul
      set DZ : ℤ := P.p ^ 2 + 4
      have hDZ_eq : (DZ : ℝ) = D := by dsimp [DZ, D]; rw [hqm1]; push_cast; ring
      have hZabs : |DZ ^ u * (lucasV P p * (k : ℤ) ^ 2 + (lucasV P p - 2) * (k : ℤ) - 1)| =
          |DZ ^ v * lucasV P p ^ 2| := by
        have hR : ((|DZ ^ u * (lucasV P p * (k : ℤ) ^ 2 + (lucasV P p - 2) * (k : ℤ) - 1)| : ℤ) :
            ℝ) = ((|DZ ^ v * lucasV P p ^ 2| : ℤ) : ℝ) := by
          push_cast; rw [hDZ_eq]; exact habs_mul
        exact_mod_cast hR
      have hZor : DZ ^ u * (lucasV P p * (k : ℤ) ^ 2 + (lucasV P p - 2) * (k : ℤ) - 1) =
          DZ ^ v * lucasV P p ^ 2 ∨
          DZ ^ u * (lucasV P p * (k : ℤ) ^ 2 + (lucasV P p - 2) * (k : ℤ) - 1) =
            -(DZ ^ v * lucasV P p ^ 2) := abs_eq_abs.mp hZabs
      have hDQne : ((P.p : ℚ) ^ 2 + 4) ≠ 0 := by positivity
      have hQor :
          let V : ℚ := lucasV P p
          let DQ : ℚ := (P.p : ℚ) ^ 2 + 4
          V * k ^ 2 + (V - 2) * k - 1 = DQ ^ ((p : ℤ) - q) * V ^ 2 ∨
            V * k ^ 2 + (V - 2) * k - 1 = -(DQ ^ ((p : ℤ) - q) * V ^ 2) := by
        dsimp only
        have hDQ_eq : ((DZ : ℤ) : ℚ) = (P.p : ℚ) ^ 2 + 4 := by dsimp [DZ]; push_cast; ring
        have hzpow : ((P.p : ℚ) ^ 2 + 4) ^ ((p : ℤ) - (q : ℤ)) =
            ((P.p : ℚ) ^ 2 + 4) ^ v / ((P.p : ℚ) ^ 2 + 4) ^ u := by
          rw [show (p : ℤ) - (q : ℤ) = (v : ℤ) - (u : ℤ) by dsimp [u, v]; omega,
            zpow_sub₀ hDQne, zpow_natCast, zpow_natCast]
        have hu_ne : ((P.p : ℚ) ^ 2 + 4) ^ u ≠ 0 := pow_ne_zero u hDQne
        rcases hZor with h1 | h1
        · left
          have h1Q : ((P.p : ℚ) ^ 2 + 4) ^ u *
              ((lucasV P p : ℚ) * k ^ 2 + ((lucasV P p : ℚ) - 2) * k - 1) =
              ((P.p : ℚ) ^ 2 + 4) ^ v * (lucasV P p : ℚ) ^ 2 := by
            have h1' : ((DZ ^ u * (lucasV P p * (k : ℤ) ^ 2 + (lucasV P p - 2) * (k : ℤ) - 1) :
                ℤ) : ℚ) = ((DZ ^ v * lucasV P p ^ 2 : ℤ) : ℚ) := by exact_mod_cast h1
            push_cast at h1'; rwa [hDQ_eq] at h1'
          rw [hzpow, div_mul_eq_mul_div, eq_div_iff hu_ne]
          linarith
        · right
          have h1Q : ((P.p : ℚ) ^ 2 + 4) ^ u *
              ((lucasV P p : ℚ) * k ^ 2 + ((lucasV P p : ℚ) - 2) * k - 1) =
              -(((P.p : ℚ) ^ 2 + 4) ^ v * (lucasV P p : ℚ) ^ 2) := by
            have h1' : ((DZ ^ u * (lucasV P p * (k : ℤ) ^ 2 + (lucasV P p - 2) * (k : ℤ) - 1) :
                ℤ) : ℚ) = ((-(DZ ^ v * lucasV P p ^ 2) : ℤ) : ℚ) := by exact_mod_cast h1
            push_cast at h1'; rwa [hDQ_eq] at h1'
          rw [hzpow, div_mul_eq_mul_div, ← neg_div, eq_div_iff hu_ne]
          linarith
      have hsol2 := lucasV_quadratic_eq_pm_discr_zpow P hqm1
        (by rcases hy with ⟨_, h⟩ | ⟨_, h⟩ <;> omega) hpodd hq (by omega) hQor
      rcases hsol2 with ⟨_, _, hk1, _⟩ | ⟨_, _, hk2, _⟩ | ⟨_, _, hk2, _⟩ <;> omega
    · -- Case `P.q ^ p = 1` (either `P.q = 1` or `P.q = -1 ∧ Even p`).
      have hqp_eq : (P.q : ℝ) ^ p = 1 := by
        rcases hy with ⟨hqm1, _⟩ | ⟨hq1, _⟩
        · have hpeven : Even p := Nat.not_odd_iff_even.mp fun ho => hneg_odd ⟨hqm1, ho⟩
          rw [hqm1]; push_cast; exact hpeven.neg_one_pow
        · rw [hq1]; norm_num
      have hfac1 : ((k : ℝ) * α ^ p - (k + 1)) * ((k : ℝ) * β ^ p - (k + 1)) =
          -(((lucasV P p : ℝ) - 2) * (k ^ 2 + k) - 1) := by
        linear_combination (k : ℝ) ^ 2 * hqp - (k : ℝ) * ((k : ℝ) + 1) * hVp +
          (k : ℝ) ^ 2 * hqp_eq
      have hfac2 : (α ^ p - 1) * (β ^ p - 1) = -((lucasV P p : ℝ) - 2) := by
        linear_combination hqp - hVp + hqp_eq
      rw [hfac1, hfac2, neg_sq, mul_neg, abs_neg] at habs_mul
      exact norm_eq_zero_q_pow_one_contra P hy hp hq hk hneg_odd hDint habs_mul
  have hz_abs : (1 : ℤ) ≤ |z| := Int.one_le_abs hz_ne
  have hz_absR : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast hz_abs
  rwa [hz, abs_mul] at hz_absR

private theorem pow_div_pow_antitone {c : ℝ} {d m n : ℕ}
    (hc : (3 / 2 : ℝ) ^ d ≤ c) (hm : 2 ≤ m) (hmn : m ≤ n) :
    (n : ℝ) ^ d / c ^ n ≤ (m : ℝ) ^ d / c ^ m := by
  have hc_pos : 0 < c := lt_of_lt_of_le (by positivity) hc
  induction hmn with
  | refl => exact le_rfl
  | @step t hmt ih =>
    refine le_trans ?_ ih
    have ht2 : (2 : ℝ) ≤ t := by exact_mod_cast (le_trans hm hmt)
    have hstep : ((t + 1 : ℕ) : ℝ) ^ d ≤ c * (t : ℝ) ^ d := by
      have h1 : ((t + 1 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * (t : ℝ) := by
        push_cast; linarith only [ht2]
      have h2 := pow_le_pow_left₀ (by positivity) h1 d
      rw [mul_pow] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right hc (by positivity))
    rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
    have hct : 0 < c ^ t := pow_pos hc_pos t
    nlinarith only [hstep, hct]

private theorem norm_terms_lt_one {α s : ℝ} {n k p q : ℕ}
    (hα_ge : (12 / 5 : ℝ) ≤ α) (hspos : 0 < s) (hs_le : s ≤ 6 / 5 * α)
    (hp : 0 < p) (hq : 0 < q) (hp11 : p ≤ 11) (hq11 : q ≤ 11) (hk37 : 37 ≤ k)
    (hn2 : 2 ≤ n) (hkp_lt : (k - 1) * p < n * q) (hnot : ¬ (p < q ∧ n ≤ 2 * q + 8)) :
    let M : ℕ := min (p * (k + 1)) (q * n)
    let u : ℕ := q - p
    let v : ℕ := p - q
    (s ^ (v + q + max u v) * (4 * (k : ℝ)) * α ^ (2 * p) *
        max 1 (2 * (k : ℝ) * (5 / 4) ^ q / 2 ^ p * α ^ u)) / α ^ (2 * n) +
      (s ^ (v + q + max u v) * (4 * (k : ℝ) ^ 3) * α ^ (3 * p)) / α ^ (2 * k) +
      (s ^ (u + max u v) * (4 * (k : ℝ)) * α ^ p) / α ^ M < 1 := by
  intro M u v
  have hα_pos : 0 < α := by linarith only [hα_ge]
  have hα_gt1 : 1 < α := by linarith only [hα_ge]
  have hk_le_12n : (k : ℝ) ≤ 12 * (n : ℝ) := by
    have hkm1 : k - 1 < n * q := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hp) hkp_lt
    have hnq : n * q ≤ 11 * n := by nlinarith only [hq11]
    have : k ≤ 12 * n := by omega
    exact_mod_cast this
  have hα_ratio (e m : ℕ) (he : e ≤ m) :
      α ^ e / α ^ m ≤ (12 / 5 : ℝ) ^ e / (12 / 5 : ℝ) ^ m := by
    rw [div_le_div_iff₀ (pow_pos hα_pos _) (by positivity)]
    have h1 : α ^ e * (12 / 5 : ℝ) ^ m =
        α ^ e * ((12 / 5 : ℝ) ^ e * (12 / 5 : ℝ) ^ (m - e)) := by
      rw [← pow_add, Nat.add_sub_cancel' he]
    have h2 : (12 / 5 : ℝ) ^ e * α ^ m =
        (12 / 5 : ℝ) ^ e * (α ^ e * α ^ (m - e)) := by
      rw [← pow_add, Nat.add_sub_cancel' he]
    rw [h1, h2]
    have h3 : (12 / 5 : ℝ) ^ (m - e) ≤ α ^ (m - e) := pow_le_pow_left₀ (by norm_num) hα_ge _
    nlinarith [mul_nonneg (pow_nonneg hα_pos.le e) (by positivity : (0 : ℝ) ≤ (12 / 5) ^ e)]
  have hT2_lt : (s ^ (v + q + max u v) * (4 * (k : ℝ) ^ 3) * α ^ (3 * p)) / α ^ (2 * k) <
      1 / 3 := by
    have he_le : v + q + max u v + 3 * p ≤ 54 := by dsimp [u, v]; omega
    have h1 : s ^ (v + q + max u v) ≤ (6 / 5 : ℝ) ^ 21 * α ^ (v + q + max u v) := by
      calc s ^ (v + q + max u v) ≤ (6 / 5 * α) ^ (v + q + max u v) :=
            pow_le_pow_left₀ hspos.le hs_le _
        _ = (6 / 5 : ℝ) ^ (v + q + max u v) * α ^ (v + q + max u v) := mul_pow _ _ _
        _ ≤ (6 / 5 : ℝ) ^ 21 * α ^ (v + q + max u v) :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (by norm_num) (by dsimp [u, v]; omega)) (by positivity)
    have hanti : (k : ℝ) ^ 3 / (12 / 5 : ℝ) ^ (2 * k) ≤ (37 : ℝ) ^ 3 / (12 / 5 : ℝ) ^ 74 := by
      have h := pow_div_pow_antitone (c := (12 / 5 : ℝ) ^ 2) (d := 3) (m := 37) (n := k)
        (by norm_num) (by omega) hk37
      rw [← pow_mul, ← pow_mul] at h
      simpa only [show 2 * 37 = 74 by norm_num, Nat.cast_ofNat] using h
    have h3 : (12 / 5 : ℝ) ^ (v + q + max u v + 3 * p) ≤ (12 / 5 : ℝ) ^ 54 :=
      pow_le_pow_right₀ (by norm_num) he_le
    have h5 : (6 / 5 : ℝ) ^ 21 * 4 * ((37 : ℝ) ^ 3 / (12 / 5 : ℝ) ^ 74) *
        (12 / 5 : ℝ) ^ 54 < 1 / 3 := by norm_num
    calc (s ^ (v + q + max u v) * (4 * (k : ℝ) ^ 3) * α ^ (3 * p)) / α ^ (2 * k)
        ≤ (6 / 5 : ℝ) ^ 21 * 4 * (k : ℝ) ^ 3 *
            (α ^ (v + q + max u v + 3 * p) / α ^ (2 * k)) := by
          rw [pow_add α]
          have hre : ((6 / 5 : ℝ) ^ 21 * α ^ (v + q + max u v) * (4 * (k : ℝ) ^ 3) *
              α ^ (3 * p)) / α ^ (2 * k) =
              (6 / 5 : ℝ) ^ 21 * 4 * (k : ℝ) ^ 3 *
                (α ^ (v + q + max u v) * α ^ (3 * p) / α ^ (2 * k)) := by ring
          rw [← hre]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)) (by positivity)
      _ ≤ (6 / 5 : ℝ) ^ 21 * 4 * (k : ℝ) ^ 3 *
            ((12 / 5 : ℝ) ^ (v + q + max u v + 3 * p) / (12 / 5 : ℝ) ^ (2 * k)) :=
          mul_le_mul_of_nonneg_left (hα_ratio _ (2 * k) (by omega)) (by positivity)
      _ = (6 / 5 : ℝ) ^ 21 * 4 * ((k : ℝ) ^ 3 / (12 / 5 : ℝ) ^ (2 * k)) *
            (12 / 5 : ℝ) ^ (v + q + max u v + 3 * p) := by ring
      _ ≤ (6 / 5 : ℝ) ^ 21 * 4 * ((37 : ℝ) ^ 3 / (12 / 5 : ℝ) ^ 74) * (12 / 5 : ℝ) ^ 54 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hanti (by positivity)) h3 (by positivity)
            (by positivity)
      _ < 1 / 3 := h5
  have hT3_lt : (s ^ (u + max u v) * (4 * (k : ℝ)) * α ^ p) / α ^ M < 1 / 3 := by
    set e := u + max u v + p
    have he_le : e ≤ 21 := by dsimp [e, u, v]; omega
    have hMe : 16 ≤ M - e := by
      have hM1 : e + 16 ≤ p * (k + 1) := by
        have h38 : 38 ≤ p * (k + 1) := by nlinarith only [hp, hk37]
        omega
      have hM2 : e + 16 ≤ q * n := by
        by_cases hpq : p < q
        · have hn_ge : 2 * q + 9 ≤ n := by omega
          have he_lt : e ≤ 2 * q := by dsimp [e, u, v]; omega
          have hq2 : 2 ≤ q := by omega
          nlinarith only [hn_ge, he_lt, hq2]
        · have hkm1 : k - 1 < n * q := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hp) hkp_lt
          have : 37 ≤ q * n := by rw [Nat.mul_comm]; omega
          omega
      have : e + 16 ≤ M := le_min hM1 hM2
      omega
    have h1 : s ^ (u + max u v) ≤ (6 / 5 : ℝ) ^ 20 * α ^ (u + max u v) := by
      calc s ^ (u + max u v) ≤ (6 / 5 * α) ^ (u + max u v) :=
            pow_le_pow_left₀ hspos.le hs_le _
        _ = (6 / 5 : ℝ) ^ (u + max u v) * α ^ (u + max u v) := mul_pow _ _ _
        _ ≤ (6 / 5 : ℝ) ^ 20 * α ^ (u + max u v) :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (by norm_num) (by dsimp [u, v]; omega)) (by positivity)
    have hk_le_M : k ≤ M := by
      have h1' : k ≤ p * (k + 1) := by nlinarith only [hp]
      have h2' : k - 1 < n * q := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hp) hkp_lt
      have h3' : k ≤ q * n := by rw [Nat.mul_comm]; omega
      exact le_min h1' h3'
    have hk_le_3Me : (k : ℝ) ≤ 3 * ((M - e : ℕ) : ℝ) := by
      have : k ≤ 3 * (M - e) := by omega
      exact_mod_cast this
    have hanti : ((M - e : ℕ) : ℝ) / (12 / 5 : ℝ) ^ (M - e) ≤ 16 / (12 / 5 : ℝ) ^ 16 := by
      have h := pow_div_pow_antitone (c := (12 / 5 : ℝ)) (d := 1) (m := 16) (n := M - e)
        (by norm_num) (by omega) hMe
      simpa only [pow_one, Nat.cast_ofNat] using h
    have hconst : (6 / 5 : ℝ) ^ 20 * 12 * (16 / (12 / 5 : ℝ) ^ 16) < 1 / 3 := by norm_num
    have hrat_eq : (12 / 5 : ℝ) ^ e / (12 / 5 : ℝ) ^ M = 1 / (12 / 5 : ℝ) ^ (M - e) := by
      have hM_eq : M = e + (M - e) := by omega
      rw [show (12 / 5 : ℝ) ^ M = (12 / 5 : ℝ) ^ e * (12 / 5 : ℝ) ^ (M - e) by
        rw [← pow_add, ← hM_eq]]
      field_simp
    calc (s ^ (u + max u v) * (4 * (k : ℝ)) * α ^ p) / α ^ M
        ≤ (6 / 5 : ℝ) ^ 20 * (4 * (3 * ((M - e : ℕ) : ℝ))) * (α ^ e / α ^ M) := by
          rw [show α ^ e = α ^ (u + max u v) * α ^ p from pow_add α _ _]
          have hre : ((6 / 5 : ℝ) ^ 20 * α ^ (u + max u v) * (4 * (3 * ((M - e : ℕ) : ℝ))) *
              α ^ p) / α ^ M =
              (6 / 5 : ℝ) ^ 20 * (4 * (3 * ((M - e : ℕ) : ℝ))) *
                (α ^ (u + max u v) * α ^ p / α ^ M) := by ring
          rw [← hre]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul h1 (by linarith only [hk_le_3Me]) (by positivity) (by positivity)
      _ ≤ (6 / 5 : ℝ) ^ 20 * (4 * (3 * ((M - e : ℕ) : ℝ))) *
            ((12 / 5 : ℝ) ^ e / (12 / 5 : ℝ) ^ M) :=
          mul_le_mul_of_nonneg_left (hα_ratio e M (by omega)) (by positivity)
      _ = (6 / 5 : ℝ) ^ 20 * 12 * (((M - e : ℕ) : ℝ) / (12 / 5 : ℝ) ^ (M - e)) := by
          rw [hrat_eq]; ring
      _ ≤ (6 / 5 : ℝ) ^ 20 * 12 * (16 / (12 / 5 : ℝ) ^ 16) :=
          mul_le_mul_of_nonneg_left hanti (by positivity)
      _ < 1 / 3 := hconst
  have hT1_lt : (s ^ (v + q + max u v) * (4 * (k : ℝ)) * α ^ (2 * p) *
      max 1 (2 * (k : ℝ) * (5 / 4) ^ q / 2 ^ p * α ^ u)) / α ^ (2 * n) < 1 / 3 := by
    have hmax_le : max (1 : ℝ) (2 * (k : ℝ) * (5 / 4) ^ q / 2 ^ p * α ^ u) ≤
        2 * (k : ℝ) * (5 / 4) ^ q * α ^ u := by
      refine max_le ?_ ?_
      · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
        have h54 : (1 : ℝ) ≤ (5 / 4) ^ q := one_le_pow₀ (by norm_num)
        have hαu : (1 : ℝ) ≤ α ^ u := one_le_pow₀ hα_gt1.le
        have h1' : (1 : ℝ) ≤ (k : ℝ) * (5 / 4) ^ q := by nlinarith only [hk1, h54]
        nlinarith only [h1', hαu]
      · exact mul_le_mul_of_nonneg_right
          (div_le_self (by positivity) (one_le_pow₀ (by norm_num))) (by positivity)
    by_cases hpq : p < q
    · have hv0 : v = 0 := by dsimp [v]; omega
      have hn_ge : 2 * q + 9 ≤ n := by omega
      have hexp_eq : v + q + max u v + 2 * p + u = 3 * q := by dsimp [u, v]; omega
      have h1 : s ^ (v + q + max u v) ≤ (6 / 5 : ℝ) ^ (2 * q) * α ^ (v + q + max u v) := by
        calc s ^ (v + q + max u v) ≤ (6 / 5 * α) ^ (v + q + max u v) :=
              pow_le_pow_left₀ hspos.le hs_le _
          _ = (6 / 5 : ℝ) ^ (v + q + max u v) * α ^ (v + q + max u v) := mul_pow _ _ _
          _ ≤ (6 / 5 : ℝ) ^ (2 * q) * α ^ (v + q + max u v) :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ (by norm_num) (by dsimp [u, v]; omega)) (by positivity)
      have hk2_le : 4 * (k : ℝ) * (2 * (k : ℝ)) ≤ 1152 * (n : ℝ) ^ 2 := by
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith only [hk_le_12n, hk0, hn0]
      have hanti : (n : ℝ) ^ 2 / (12 / 5 : ℝ) ^ (2 * n) ≤
          ((2 * q + 9 : ℕ) : ℝ) ^ 2 / (12 / 5 : ℝ) ^ (4 * q + 18) := by
        have h := pow_div_pow_antitone (c := (12 / 5 : ℝ) ^ 2) (d := 2) (m := 2 * q + 9) (n := n)
          (by norm_num) (by omega) hn_ge
        rw [← pow_mul, ← pow_mul] at h
        simpa only [show 2 * (2 * q + 9) = 4 * q + 18 by omega] using h
      have hq31 : ((2 * q + 9 : ℕ) : ℝ) ^ 2 ≤ 961 := by
        have : (2 * q + 9 : ℕ) ≤ 31 := by omega
        have h' : ((2 * q + 9 : ℕ) : ℝ) ≤ 31 := by exact_mod_cast this
        nlinarith only [h']
      have hbase_le : ((6 / 5 : ℝ) ^ 2 * (5 / 4 : ℝ) * (12 / 5 : ℝ) ^ 3 /
          (12 / 5 : ℝ) ^ 4) ^ q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hconst : 1152 * 961 / (12 / 5 : ℝ) ^ 18 < 1 / 3 := by norm_num
      calc (s ^ (v + q + max u v) * (4 * (k : ℝ)) * α ^ (2 * p) *
            max 1 (2 * (k : ℝ) * (5 / 4) ^ q / 2 ^ p * α ^ u)) / α ^ (2 * n)
          ≤ (6 / 5 : ℝ) ^ (2 * q) * 1152 * (5 / 4 : ℝ) ^ q * (n : ℝ) ^ 2 *
              (α ^ (3 * q) / α ^ (2 * n)) := by
            have hstep1 : s ^ (v + q + max u v) * (4 * (k : ℝ)) * α ^ (2 * p) *
                max 1 (2 * (k : ℝ) * (5 / 4) ^ q / 2 ^ p * α ^ u) ≤
                ((6 / 5 : ℝ) ^ (2 * q) * α ^ (v + q + max u v)) * (4 * (k : ℝ)) * α ^ (2 * p) *
                  (2 * (k : ℝ) * (5 / 4) ^ q * α ^ u) := by
              refine mul_le_mul ?_ hmax_le (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
            have hre1 : ((6 / 5 : ℝ) ^ (2 * q) * α ^ (v + q + max u v)) * (4 * (k : ℝ)) *
                α ^ (2 * p) * (2 * (k : ℝ) * (5 / 4) ^ q * α ^ u) =
                (6 / 5 : ℝ) ^ (2 * q) * (4 * (k : ℝ) * (2 * (k : ℝ))) * (5 / 4) ^ q *
                  α ^ (3 * q) := by
              rw [← hexp_eq, pow_add, pow_add]; ring
            have hstep2 : (6 / 5 : ℝ) ^ (2 * q) * (4 * (k : ℝ) * (2 * (k : ℝ))) * (5 / 4) ^ q *
                α ^ (3 * q) ≤
                (6 / 5 : ℝ) ^ (2 * q) * (1152 * (n : ℝ) ^ 2) * (5 / 4) ^ q * α ^ (3 * q) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hk2_le (by positivity)) (by positivity)
            have hre2 : (6 / 5 : ℝ) ^ (2 * q) * (1152 * (n : ℝ) ^ 2) * (5 / 4) ^ q *
                α ^ (3 * q) / α ^ (2 * n) =
                (6 / 5 : ℝ) ^ (2 * q) * 1152 * (5 / 4 : ℝ) ^ q * (n : ℝ) ^ 2 *
                  (α ^ (3 * q) / α ^ (2 * n)) := by ring
            rw [← hre2]
            exact div_le_div_of_nonneg_right (hstep1.trans (hre1.le.trans hstep2)) (by positivity)
        _ ≤ (6 / 5 : ℝ) ^ (2 * q) * 1152 * (5 / 4 : ℝ) ^ q * (n : ℝ) ^ 2 *
              ((12 / 5 : ℝ) ^ (3 * q) / (12 / 5 : ℝ) ^ (2 * n)) :=
            mul_le_mul_of_nonneg_left (hα_ratio (3 * q) (2 * n) (by omega)) (by positivity)
        _ = (6 / 5 : ℝ) ^ (2 * q) * 1152 * (5 / 4 : ℝ) ^ q * (12 / 5 : ℝ) ^ (3 * q) *
              ((n : ℝ) ^ 2 / (12 / 5 : ℝ) ^ (2 * n)) := by ring
        _ ≤ (6 / 5 : ℝ) ^ (2 * q) * 1152 * (5 / 4 : ℝ) ^ q * (12 / 5 : ℝ) ^ (3 * q) *
              (((2 * q + 9 : ℕ) : ℝ) ^ 2 / (12 / 5 : ℝ) ^ (4 * q + 18)) :=
            mul_le_mul_of_nonneg_left hanti (by positivity)
        _ ≤ (6 / 5 : ℝ) ^ (2 * q) * 1152 * (5 / 4 : ℝ) ^ q * (12 / 5 : ℝ) ^ (3 * q) *
              (961 / (12 / 5 : ℝ) ^ (4 * q + 18)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hq31 (by positivity)) (by positivity)
        _ = (1152 * 961 / (12 / 5 : ℝ) ^ 18) *
              ((6 / 5 : ℝ) ^ 2 * (5 / 4 : ℝ) * (12 / 5 : ℝ) ^ 3 / (12 / 5 : ℝ) ^ 4) ^ q := by
            have hq_eq : ((6 / 5 : ℝ) ^ 2 * (5 / 4 : ℝ) * (12 / 5 : ℝ) ^ 3 /
                (12 / 5 : ℝ) ^ 4) ^ q =
                (6 / 5 : ℝ) ^ (2 * q) * (5 / 4 : ℝ) ^ q * (12 / 5 : ℝ) ^ (3 * q) /
                  (12 / 5 : ℝ) ^ (4 * q) := by
              rw [div_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
            rw [hq_eq, pow_add]
            ring
        _ ≤ (1152 * 961 / (12 / 5 : ℝ) ^ 18) * 1 :=
            mul_le_mul_of_nonneg_left hbase_le (by positivity)
        _ < 1 / 3 := by linarith only [hconst]
    · have hu0 : u = 0 := by dsimp [u]; omega
      have hqp : q ≤ p := by omega
      have hkm1_lt_n : k - 1 < n := by
        have h1' : (k - 1) * q ≤ (k - 1) * p := Nat.mul_le_mul_left _ hqp
        exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h1' hkp_lt)
      have hn37 : 37 ≤ n := by omega
      have he_le : v + q + max u v + 2 * p + u ≤ 43 := by dsimp [u, v]; omega
      have h1 : s ^ (v + q + max u v) ≤ (6 / 5 : ℝ) ^ 21 * α ^ (v + q + max u v) := by
        calc s ^ (v + q + max u v) ≤ (6 / 5 * α) ^ (v + q + max u v) :=
              pow_le_pow_left₀ hspos.le hs_le _
          _ = (6 / 5 : ℝ) ^ (v + q + max u v) * α ^ (v + q + max u v) := mul_pow _ _ _
          _ ≤ (6 / 5 : ℝ) ^ 21 * α ^ (v + q + max u v) :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ (by norm_num) (by dsimp [u, v]; omega)) (by positivity)
      have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show k ≤ n by omega)
      have hk2_le : 4 * (k : ℝ) * (2 * (k : ℝ)) ≤ 8 * (n : ℝ) ^ 2 := by
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith only [hk_le_n, hk0, hn0]
      have h54 : (5 / 4 : ℝ) ^ q ≤ (5 / 4) ^ 11 := pow_le_pow_right₀ (by norm_num) hq11
      have hanti : (n : ℝ) ^ 2 / (12 / 5 : ℝ) ^ (2 * n) ≤ (37 : ℝ) ^ 2 / (12 / 5 : ℝ) ^ 74 := by
        have h := pow_div_pow_antitone (c := (12 / 5 : ℝ) ^ 2) (d := 2) (m := 37) (n := n)
          (by norm_num) (by omega) hn37
        rw [← pow_mul, ← pow_mul] at h
        simpa only [show 2 * 37 = 74 by norm_num, Nat.cast_ofNat] using h
      have h4 : (12 / 5 : ℝ) ^ (v + q + max u v + 2 * p + u) ≤ (12 / 5 : ℝ) ^ 43 :=
        pow_le_pow_right₀ (by norm_num) he_le
      have h5 : (6 / 5 : ℝ) ^ 21 * 8 * (5 / 4 : ℝ) ^ 11 *
          ((37 : ℝ) ^ 2 / (12 / 5 : ℝ) ^ 74) * (12 / 5 : ℝ) ^ 43 < 1 / 3 := by norm_num
      calc (s ^ (v + q + max u v) * (4 * (k : ℝ)) * α ^ (2 * p) *
            max 1 (2 * (k : ℝ) * (5 / 4) ^ q / 2 ^ p * α ^ u)) / α ^ (2 * n)
          ≤ (6 / 5 : ℝ) ^ 21 * 8 * (5 / 4 : ℝ) ^ 11 * (n : ℝ) ^ 2 *
              (α ^ (v + q + max u v + 2 * p + u) / α ^ (2 * n)) := by
            have hstep1 : s ^ (v + q + max u v) * (4 * (k : ℝ)) * α ^ (2 * p) *
                max 1 (2 * (k : ℝ) * (5 / 4) ^ q / 2 ^ p * α ^ u) ≤
                ((6 / 5 : ℝ) ^ 21 * α ^ (v + q + max u v)) * (4 * (k : ℝ)) * α ^ (2 * p) *
                  (2 * (k : ℝ) * (5 / 4) ^ q * α ^ u) := by
              refine mul_le_mul ?_ hmax_le (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
            have hre1 : ((6 / 5 : ℝ) ^ 21 * α ^ (v + q + max u v)) * (4 * (k : ℝ)) * α ^ (2 * p) *
                (2 * (k : ℝ) * (5 / 4) ^ q * α ^ u) =
                (6 / 5 : ℝ) ^ 21 * (4 * (k : ℝ) * (2 * (k : ℝ))) * (5 / 4) ^ q *
                  α ^ (v + q + max u v + 2 * p + u) := by
              rw [pow_add, pow_add]; ring
            have hstep2 : (6 / 5 : ℝ) ^ 21 * (4 * (k : ℝ) * (2 * (k : ℝ))) * (5 / 4) ^ q *
                α ^ (v + q + max u v + 2 * p + u) ≤
                (6 / 5 : ℝ) ^ 21 * (8 * (n : ℝ) ^ 2) * (5 / 4) ^ 11 *
                  α ^ (v + q + max u v + 2 * p + u) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul (mul_le_mul_of_nonneg_left hk2_le (by positivity)) h54
                (by positivity) (by positivity)
            have hre2 : (6 / 5 : ℝ) ^ 21 * (8 * (n : ℝ) ^ 2) * (5 / 4) ^ 11 *
                α ^ (v + q + max u v + 2 * p + u) / α ^ (2 * n) =
                (6 / 5 : ℝ) ^ 21 * 8 * (5 / 4 : ℝ) ^ 11 * (n : ℝ) ^ 2 *
                  (α ^ (v + q + max u v + 2 * p + u) / α ^ (2 * n)) := by ring
            rw [← hre2]
            exact div_le_div_of_nonneg_right (hstep1.trans (hre1.le.trans hstep2)) (by positivity)
        _ ≤ (6 / 5 : ℝ) ^ 21 * 8 * (5 / 4 : ℝ) ^ 11 * (n : ℝ) ^ 2 *
              ((12 / 5 : ℝ) ^ (v + q + max u v + 2 * p + u) / (12 / 5 : ℝ) ^ (2 * n)) :=
            mul_le_mul_of_nonneg_left (hα_ratio _ (2 * n) (by omega)) (by positivity)
        _ = (6 / 5 : ℝ) ^ 21 * 8 * (5 / 4 : ℝ) ^ 11 *
              ((n : ℝ) ^ 2 / (12 / 5 : ℝ) ^ (2 * n)) *
              (12 / 5 : ℝ) ^ (v + q + max u v + 2 * p + u) := by ring
        _ ≤ (6 / 5 : ℝ) ^ 21 * 8 * (5 / 4 : ℝ) ^ 11 *
              ((37 : ℝ) ^ 2 / (12 / 5 : ℝ) ^ 74) * (12 / 5 : ℝ) ^ 43 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hanti (by positivity)) h4 (by positivity)
              (by positivity)
        _ < 1 / 3 := h5
  linarith only [hT1_lt, hT2_lt, hT3_lt]

private theorem norm_caseB_contradiction (P : LucasSequenceParams)
    (hy : (P.q = -1 ∧ 2 ≤ P.p) ∨ (P.q = 1 ∧ 3 ≤ P.p)) {n k p q : ℕ}
    (hn : 0 < n) (hp : 0 < p) (hq : 0 < q) (hp11 : p ≤ 11) (hq11 : q ≤ 11) (hk : 3 ≤ k)
    (hsol : ∑ j ∈ Finset.Icc 1 k, (j : ℤ) * lucasU P j ^ p = lucasU P n ^ q)
    (hy_or : P.q = 1 ∨ P.q = -1) (hDint : 0 < P.p ^ 2 - 4 * P.q)
    (hα_ge : (12 / 5 : ℝ) ≤ ((P.p : ℝ) + Real.sqrt ((P.p : ℝ) ^ 2 - 4 * P.q)) / 2)
    (hs_gt2 : 2 < Real.sqrt ((P.p : ℝ) ^ 2 - 4 * P.q))
    (hβ_abs : |((P.p : ℝ) - Real.sqrt ((P.p : ℝ) ^ 2 - 4 * P.q)) / 2| ≤ 5 / 12)
    (hs_le : Real.sqrt ((P.p : ℝ) ^ 2 - 4 * P.q) ≤
      6 / 5 * (((P.p : ℝ) + Real.sqrt ((P.p : ℝ) ^ 2 - 4 * P.q)) / 2))
    (hn2 : 2 ≤ n) (hk37 : 37 ≤ k) (hkp_lt : (k - 1) * p < n * q)
    (hexp_hi : (((P.p : ℝ) + Real.sqrt ((P.p : ℝ) ^ 2 - 4 * P.q)) / 2) ^ ((n - 1) * q) <
      2 * (k : ℝ) * (5 / 4) ^ q / 2 ^ p *
        (((P.p : ℝ) + Real.sqrt ((P.p : ℝ) ^ 2 - 4 * P.q)) / 2) ^ (k * p))
    (hnot : ¬ (p < q ∧ n ≤ 2 * q + 8)) : False := by
  set D : ℝ := (P.p : ℝ) ^ 2 - 4 * P.q
  set s : ℝ := Real.sqrt D
  set α : ℝ := (P.p + s) / 2
  set β : ℝ := (P.p - s) / 2
  have hDpos : 0 < D := by dsimp [D]; exact_mod_cast hDint
  have hspos : 0 < s := Real.sqrt_pos.mpr hDpos
  have hα_pos : 0 < α := by linarith only [hα_ge]
  have hα_gt1 : 1 < α := by linarith only [hα_ge]
  have hnorm := norm_ge_one_of_weighted_power_sum P hy hp hq hk (n := n)
  obtain ⟨R₁, R₂, hR₁, hR₂, hrem⟩ := exists_remainders_weighted_power_sum P hy_or (by omega)
    hDint hn hp hq hk hsol
  set M : ℕ := min (p * (k + 1)) (q * n)
  set a : ℕ := p * (k + 1) - M
  set b : ℕ := q * n - M
  set u : ℕ := q - p
  set v : ℕ := p - q
  set ξ : ℝ := s ^ u * ((k : ℝ) * α ^ p - (k + 1)) * α ^ a - s ^ v * (α ^ p - 1) ^ 2 * α ^ b
  set ξbar : ℝ :=
    (-s) ^ u * ((k : ℝ) * β ^ p - (k + 1)) * β ^ a - (-s) ^ v * (β ^ p - 1) ^ 2 * β ^ b
  change 1 ≤ |ξ| * |ξbar| at hnorm
  change |R₁| < (k : ℝ) ^ 2 * α ^ ((k : ℝ) * ((p : ℝ) - 2)) at hR₁
  change |R₂| < α ^ ((n : ℝ) * ((q : ℝ) - 2)) at hR₂
  change D ^ (((q : ℝ) - p) / 2) * ((k : ℝ) * α ^ p - (k + 1)) / (α ^ p - 1) ^ 2 *
      α ^ (p * (k + 1)) - α ^ (q * n) =
    D ^ ((q : ℝ) / 2) * R₂ - D ^ ((q : ℝ) / 2) * R₁ -
      D ^ (((q : ℝ) - p) / 2) * α ^ p / (α ^ p - 1) ^ 2 at hrem
  have hsp (t : ℕ) : s ^ t = D ^ ((t : ℝ) / 2) := by
    rw [Real.rpow_div_two_eq_sqrt (t : ℝ) hDpos.le, Real.rpow_natCast]
  have hsuv : D ^ (((q : ℝ) - p) / 2) = s ^ u / s ^ v := by
    have hexp : ((q : ℝ) - p) / 2 = (u : ℝ) / 2 - (v : ℝ) / 2 := by
      dsimp [u, v]
      by_cases h : p ≤ q
      · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; simp
      · rw [Nat.sub_eq_zero_of_le (by omega : q ≤ p), Nat.cast_sub (by omega : q ≤ p)]
        simp; ring
    rw [hexp, Real.rpow_sub hDpos, hsp u, hsp v]
  have hαp_gt1 : 1 < α ^ p := one_lt_pow₀ hα_gt1 hp.ne'
  have hαp_sub_pos : 0 < α ^ p - 1 := sub_pos.mpr hαp_gt1
  have hξ_eq : ξ = s ^ v * (α ^ p - 1) ^ 2 / α ^ M *
      (s ^ q * R₂ - s ^ q * R₁ - s ^ u / s ^ v * α ^ p / (α ^ p - 1) ^ 2) := by
    have hL : D ^ (((q : ℝ) - p) / 2) * ((k : ℝ) * α ^ p - (k + 1)) / (α ^ p - 1) ^ 2 *
        α ^ (p * (k + 1)) - α ^ (q * n) =
        ξ * α ^ M / (s ^ v * (α ^ p - 1) ^ 2) := by
      rw [hsuv]
      have haM : α ^ (p * (k + 1)) = α ^ a * α ^ M := by
        rw [← pow_add, show a + M = p * (k + 1) by dsimp [a, M]; omega]
      have hbM : α ^ (q * n) = α ^ b * α ^ M := by
        rw [← pow_add, show b + M = q * n by dsimp [b, M]; omega]
      rw [haM, hbM]
      dsimp [ξ]
      field_simp [hspos.ne', hαp_sub_pos.ne']
    rw [hL, ← hsp q, hsuv] at hrem
    have hden_ne : s ^ v * (α ^ p - 1) ^ 2 ≠ 0 := by positivity
    have hαM_ne : α ^ M ≠ 0 := pow_ne_zero M hα_pos.ne'
    field_simp [hden_ne, hαM_ne] at hrem ⊢
    linarith only [hrem]
  have hξbar_le : |ξbar| ≤ 4 * (k : ℝ) * s ^ max u v := by
    have hβp : |β ^ p| ≤ 1 := by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg β) (by linarith only [hβ_abs])
    have hβa : |β ^ a| ≤ 1 := by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg β) (by linarith only [hβ_abs])
    have hβb : |β ^ b| ≤ 1 := by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg β) (by linarith only [hβ_abs])
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hk1_0 : (0 : ℝ) ≤ (k : ℝ) + 1 := by linarith only [hk0]
    have h1 : |(k : ℝ) * β ^ p - (k + 1)| ≤ 2 * (k : ℝ) + 1 := by
      calc |(k : ℝ) * β ^ p - (k + 1)|
          ≤ |(k : ℝ) * β ^ p| + |(k : ℝ) + 1| := abs_sub _ _
        _ = (k : ℝ) * |β ^ p| + ((k : ℝ) + 1) := by
            rw [abs_mul, abs_of_nonneg hk0, abs_of_nonneg hk1_0]
        _ ≤ (k : ℝ) * 1 + ((k : ℝ) + 1) := by nlinarith only [hβp, hk0]
        _ = 2 * (k : ℝ) + 1 := by ring
    have h2 : |(β ^ p - 1) ^ 2| ≤ 4 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      have hle2 : |β ^ p - 1| ≤ 2 := by
        calc |β ^ p - 1| ≤ |β ^ p| + |1| := abs_sub _ _
          _ ≤ 1 + 1 := by simp only [abs_one]; linarith only [hβp]
          _ = 2 := by norm_num
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hle2 2
      rw [sq_abs] at hsq
      norm_num at hsq; exact hsq
    have hsu : s ^ u ≤ s ^ max u v :=
      pow_le_pow_right₀ (by linarith only [hs_gt2]) (le_max_left u v)
    have hsv : s ^ v ≤ s ^ max u v :=
      pow_le_pow_right₀ (by linarith only [hs_gt2]) (le_max_right u v)
    have hLbar : |(-s) ^ u * ((k : ℝ) * β ^ p - (k + 1)) * β ^ a| ≤
        s ^ max u v * (2 * (k : ℝ) + 1) := by
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_of_pos hspos]
      calc s ^ u * |(k : ℝ) * β ^ p - (k + 1)| * |β ^ a|
          ≤ s ^ u * (2 * (k : ℝ) + 1) * 1 := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) hβa (abs_nonneg _)
              (by positivity)
        _ ≤ s ^ max u v * (2 * (k : ℝ) + 1) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_right hsu (by positivity)
    have hRbar : |(-s) ^ v * (β ^ p - 1) ^ 2 * β ^ b| ≤ s ^ max u v * 4 := by
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_of_pos hspos]
      calc s ^ v * |(β ^ p - 1) ^ 2| * |β ^ b|
          ≤ s ^ v * 4 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) hβb
            (abs_nonneg _) (by positivity)
        _ ≤ s ^ max u v * 4 := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hsv (by norm_num)
    have hk37R : (37 : ℝ) ≤ k := by exact_mod_cast hk37
    calc |ξbar| ≤ |(-s) ^ u * ((k : ℝ) * β ^ p - (k + 1)) * β ^ a| +
          |(-s) ^ v * (β ^ p - 1) ^ 2 * β ^ b| := abs_sub _ _
      _ ≤ s ^ max u v * (2 * (k : ℝ) + 1) + s ^ max u v * 4 := add_le_add hLbar hRbar
      _ = (2 * (k : ℝ) + 5) * s ^ max u v := by ring
      _ ≤ 4 * (k : ℝ) * s ^ max u v := by
          exact mul_le_mul_of_nonneg_right (by linarith only [hk37R]) (by positivity)
  have hE_le : |s ^ q * R₂ - s ^ q * R₁ - s ^ u / s ^ v * α ^ p / (α ^ p - 1) ^ 2| ≤
      s ^ q * α ^ ((n : ℝ) * ((q : ℝ) - 2)) +
        s ^ q * (k : ℝ) ^ 2 * α ^ ((k : ℝ) * ((p : ℝ) - 2)) +
        s ^ u / s ^ v * α ^ p / (α ^ p - 1) ^ 2 := by
    have h1 : |s ^ q * R₂| ≤ s ^ q * α ^ ((n : ℝ) * ((q : ℝ) - 2)) := by
      rw [abs_mul, abs_of_pos (pow_pos hspos q)]
      exact mul_le_mul_of_nonneg_left hR₂.le (by positivity)
    have h2 : |s ^ q * R₁| ≤ s ^ q * (k : ℝ) ^ 2 * α ^ ((k : ℝ) * ((p : ℝ) - 2)) := by
      rw [abs_mul, abs_of_pos (pow_pos hspos q), mul_assoc]
      exact mul_le_mul_of_nonneg_left hR₁.le (by positivity)
    have h3 : |s ^ u / s ^ v * α ^ p / (α ^ p - 1) ^ 2| =
        s ^ u / s ^ v * α ^ p / (α ^ p - 1) ^ 2 := abs_of_pos (by positivity)
    calc |s ^ q * R₂ - s ^ q * R₁ - s ^ u / s ^ v * α ^ p / (α ^ p - 1) ^ 2|
        ≤ |s ^ q * R₂ - s ^ q * R₁| + |s ^ u / s ^ v * α ^ p / (α ^ p - 1) ^ 2| := abs_sub _ _
      _ ≤ (|s ^ q * R₂| + |s ^ q * R₁|) + |s ^ u / s ^ v * α ^ p / (α ^ p - 1) ^ 2| :=
        add_le_add (abs_sub _ _) le_rfl
      _ ≤ _ := by rw [h3]; linarith only [h1, h2]
  have hξ_le : |ξ| ≤ s ^ v * α ^ (2 * p) / α ^ M *
      (s ^ q * α ^ ((n : ℝ) * ((q : ℝ) - 2)) +
        s ^ q * (k : ℝ) ^ 2 * α ^ ((k : ℝ) * ((p : ℝ) - 2))) +
      s ^ u * α ^ p / α ^ M := by
    rw [hξ_eq, abs_mul, abs_of_pos (by positivity : 0 < s ^ v * (α ^ p - 1) ^ 2 / α ^ M)]
    have hmul := mul_le_mul_of_nonneg_left hE_le
      (by positivity : 0 ≤ s ^ v * (α ^ p - 1) ^ 2 / α ^ M)
    have h3simp : s ^ v * (α ^ p - 1) ^ 2 / α ^ M *
        (s ^ u / s ^ v * α ^ p / (α ^ p - 1) ^ 2) = s ^ u * α ^ p / α ^ M := by
      field_simp [hspos.ne', hαp_sub_pos.ne', hα_pos.ne']
    have hαp_le : (α ^ p - 1) ^ 2 ≤ α ^ (2 * p) := by
      rw [mul_comm, pow_mul]
      exact pow_le_pow_left₀ hαp_sub_pos.le (by linarith) 2
    have hfac_le : s ^ v * (α ^ p - 1) ^ 2 / α ^ M ≤ s ^ v * α ^ (2 * p) / α ^ M :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hαp_le (by positivity)) (by positivity)
    rw [mul_add, h3simp] at hmul
    have h12 := mul_le_mul_of_nonneg_right hfac_le
      (by positivity : 0 ≤ s ^ q * α ^ ((n : ℝ) * ((q : ℝ) - 2)) +
        s ^ q * (k : ℝ) ^ 2 * α ^ ((k : ℝ) * ((p : ℝ) - 2)))
    linarith only [hmul, h12]
  have hα_qn_div_M : α ^ (q * n) / α ^ M ≤
      max 1 (2 * (k : ℝ) * (5 / 4) ^ q / 2 ^ p * α ^ u) := by
    by_cases hle : q * n ≤ p * (k + 1)
    · have hM : M = q * n := Nat.min_eq_right hle
      rw [hM, div_self (pow_ne_zero _ hα_pos.ne')]
      exact le_max_left _ _
    · have hM : M = p * (k + 1) := Nat.min_eq_left (by omega)
      rw [hM]
      refine le_trans ?_ (le_max_right _ _)
      rw [div_le_iff₀ (pow_pos hα_pos _)]
      have h1 : α ^ (q * n) = α ^ ((n - 1) * q) * α ^ q := by
        rw [← pow_add, show (n - 1) * q + q = q * n by
          rw [Nat.mul_comm q n, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]]
      have h2 : α ^ (p * (k + 1)) = α ^ (k * p) * α ^ p := by
        rw [← pow_add, show k * p + p = p * (k + 1) by ring]
      rw [h1, h2]
      have hqpu : α ^ q ≤ α ^ u * α ^ p := by
        rw [← pow_add]; exact pow_le_pow_right₀ hα_gt1.le (by dsimp [u]; omega)
      have hstep := mul_lt_mul_of_pos_right hexp_hi (pow_pos hα_pos q)
      have hstep2 : 2 * (k : ℝ) * (5 / 4) ^ q / 2 ^ p * α ^ (k * p) * α ^ q ≤
          2 * (k : ℝ) * (5 / 4) ^ q / 2 ^ p * α ^ u * (α ^ (k * p) * α ^ p) := by
        have : 2 * (k : ℝ) * (5 / 4) ^ q / 2 ^ p * α ^ u * (α ^ (k * p) * α ^ p) =
            2 * (k : ℝ) * (5 / 4) ^ q / 2 ^ p * α ^ (k * p) * (α ^ u * α ^ p) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hqpu (by positivity)
      linarith only [hstep, hstep2]
  have hα_kp_div_M : α ^ (k * p) / α ^ M ≤ α ^ p := by
    have hM_ge : (k - 1) * p ≤ M := by
      have h1 : (k - 1) * p ≤ p * (k + 1) := by
        rw [Nat.mul_comm p]; exact Nat.mul_le_mul_right p (by omega)
      have h2 : (k - 1) * p ≤ q * n := by rw [Nat.mul_comm q n]; exact hkp_lt.le
      exact le_min h1 h2
    rw [div_le_iff₀ (pow_pos hα_pos _), ← pow_add]
    exact pow_le_pow_right₀ hα_gt1.le (by
      have : (k - 1) * p + p = k * p := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
      omega)
  have hrpow_n : α ^ ((n : ℝ) * ((q : ℝ) - 2)) = α ^ (q * n) / α ^ (2 * n) := by
    rw [show (n : ℝ) * ((q : ℝ) - 2) = ((q * n : ℕ) : ℝ) - ((2 * n : ℕ) : ℝ) by
        push_cast; ring, Real.rpow_sub hα_pos, Real.rpow_natCast, Real.rpow_natCast]
  have hrpow_k : α ^ ((k : ℝ) * ((p : ℝ) - 2)) = α ^ (k * p) / α ^ (2 * k) := by
    rw [show (k : ℝ) * ((p : ℝ) - 2) = ((k * p : ℕ) : ℝ) - ((2 * k : ℕ) : ℝ) by
        push_cast; ring, Real.rpow_sub hα_pos, Real.rpow_natCast, Real.rpow_natCast]
  rw [hrpow_n, hrpow_k] at hξ_le
  have hprod_le : |ξ| * |ξbar| ≤
      (s ^ (v + q + max u v) * (4 * (k : ℝ)) * α ^ (2 * p) *
          max 1 (2 * (k : ℝ) * (5 / 4) ^ q / 2 ^ p * α ^ u)) / α ^ (2 * n) +
      (s ^ (v + q + max u v) * (4 * (k : ℝ) ^ 3) * α ^ (3 * p)) / α ^ (2 * k) +
      (s ^ (u + max u v) * (4 * (k : ℝ)) * α ^ p) / α ^ M := by
    have hmul := mul_le_mul hξ_le hξbar_le (abs_nonneg _) (by positivity)
    have ht1 : s ^ v * α ^ (2 * p) / α ^ M * (s ^ q * (α ^ (q * n) / α ^ (2 * n))) *
        (4 * (k : ℝ) * s ^ max u v) ≤
        (s ^ (v + q + max u v) * (4 * (k : ℝ)) * α ^ (2 * p) *
          max 1 (2 * (k : ℝ) * (5 / 4) ^ q / 2 ^ p * α ^ u)) / α ^ (2 * n) := by
      have hre : s ^ v * α ^ (2 * p) / α ^ M * (s ^ q * (α ^ (q * n) / α ^ (2 * n))) *
          (4 * (k : ℝ) * s ^ max u v) =
          (s ^ (v + q + max u v) * (4 * (k : ℝ)) * α ^ (2 * p) *
            (α ^ (q * n) / α ^ M)) / α ^ (2 * n) := by
        rw [pow_add, pow_add]; ring
      rw [hre]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hα_qn_div_M (by positivity)) (by positivity)
    have ht2 : s ^ v * α ^ (2 * p) / α ^ M * (s ^ q * (k : ℝ) ^ 2 * (α ^ (k * p) / α ^ (2 * k))) *
        (4 * (k : ℝ) * s ^ max u v) ≤
        (s ^ (v + q + max u v) * (4 * (k : ℝ) ^ 3) * α ^ (3 * p)) / α ^ (2 * k) := by
      have hre : s ^ v * α ^ (2 * p) / α ^ M *
          (s ^ q * (k : ℝ) ^ 2 * (α ^ (k * p) / α ^ (2 * k))) * (4 * (k : ℝ) * s ^ max u v) =
          (s ^ (v + q + max u v) * (4 * (k : ℝ) ^ 3) * α ^ (2 * p) *
            (α ^ (k * p) / α ^ M)) / α ^ (2 * k) := by
        rw [pow_add, pow_add]; ring
      rw [hre, show 3 * p = 2 * p + p by omega, pow_add α,
        mul_assoc (s ^ (v + q + max u v) * (4 * (k : ℝ) ^ 3))]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hα_kp_div_M (by positivity)) (by positivity))
        (by positivity)
    have ht3 : s ^ u * α ^ p / α ^ M * (4 * (k : ℝ) * s ^ max u v) =
        (s ^ (u + max u v) * (4 * (k : ℝ)) * α ^ p) / α ^ M := by
      rw [pow_add]; ring
    calc |ξ| * |ξbar|
        ≤ _ := hmul
      _ = s ^ v * α ^ (2 * p) / α ^ M * (s ^ q * (α ^ (q * n) / α ^ (2 * n))) *
            (4 * (k : ℝ) * s ^ max u v) +
          s ^ v * α ^ (2 * p) / α ^ M *
            (s ^ q * (k : ℝ) ^ 2 * (α ^ (k * p) / α ^ (2 * k))) * (4 * (k : ℝ) * s ^ max u v) +
          s ^ u * α ^ p / α ^ M * (4 * (k : ℝ) * s ^ max u v) := by ring
      _ ≤ _ := by rw [ht3]; linarith only [ht1, ht2]
  have hlt1 := norm_terms_lt_one hα_ge hspos hs_le hp hq hp11 hq11 hk37 hn2 hkp_lt hnot
  linarith only [hnorm, hprod_le, hlt1]

private theorem norm_bound_reduction (P : LucasSequenceParams)
    (hy : (P.q = -1 ∧ 2 ≤ P.p) ∨ (P.q = 1 ∧ 3 ≤ P.p)) {n k p q : ℕ}
    (hn : 0 < n) (hp : 0 < p) (hq : 0 < q) (hp11 : p ≤ 11) (hq11 : q ≤ 11) (hk : 3 ≤ k)
    (hsol : ∑ j ∈ Finset.Icc 1 k, (j : ℤ) * lucasU P j ^ p = lucasU P n ^ q) :
    (k ≤ 36 ∧ (k - 1) * p ≤ n * q ∧ (n - 1) * q < k * p + 7) ∨
      (p < q ∧ 35 ≤ k ∧ n ≤ 2 * q + 8 ∧ (k - 1) * p < n * q ∧ (n - 1) * q < k * p + 10) := by
  have hx1 : 1 ≤ P.p := by rcases hy with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hy_or : P.q = 1 ∨ P.q = -1 := by rcases hy with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have hyabs : |P.q + 1| ≤ P.p := by
    rcases hy with ⟨hq', hp'⟩ | ⟨hq', hp'⟩ <;> (rw [hq']; norm_num; omega)
  have hDint : 0 < P.p ^ 2 - 4 * P.q := by
    rcases hy with ⟨hq', hp'⟩ | ⟨hq', hp'⟩ <;> (rw [hq']; nlinarith)
  set D : ℝ := (P.p : ℝ) ^ 2 - 4 * P.q
  set s : ℝ := Real.sqrt D
  set α : ℝ := ((P.p : ℝ) + s) / 2
  set β : ℝ := ((P.p : ℝ) - s) / 2
  have hDpos : 0 < D := by dsimp [D]; exact_mod_cast hDint
  have hs2 : s ^ 2 = D := Real.sq_sqrt hDpos.le
  have hspos : 0 < s := Real.sqrt_pos.mpr hDpos
  have hsum : α + β = P.p := by dsimp [α, β]; ring
  have hprod : α * β = P.q := by dsimp [α, β, D]; nlinarith [hs2]
  have hdiff : α - β = s := by dsimp [α, β]; ring
  -- Uniform root bounds: `12 / 5 ≤ α`, `s ≤ 6 / 5 * α`, `4 / 5 * α ≤ P.p`, `2 < s`, `|β| < 1`.
  have hα_ge : (12 / 5 : ℝ) ≤ α := by
    rcases hy with ⟨hqm1, hx2⟩ | ⟨hq1, hx3⟩
    · have hx2R : (2 : ℝ) ≤ P.p := by exact_mod_cast hx2
      have hs_ge : (14 / 5 : ℝ) ≤ s := by
        apply Real.le_sqrt_of_sq_le
        dsimp [D]; rw [hqm1]; push_cast; nlinarith only [hx2R]
      dsimp [α]; linarith only [hx2R, hs_ge]
    · have hx3R : (3 : ℝ) ≤ P.p := by exact_mod_cast hx3
      have hs_ge : (11 / 5 : ℝ) ≤ s := by
        apply Real.le_sqrt_of_sq_le
        dsimp [D]; rw [hq1]; push_cast; nlinarith only [hx3R]
      dsimp [α]; linarith only [hx3R, hs_ge]
  have hα_pos : 0 < α := by linarith only [hα_ge]
  have hα_gt1 : 1 < α := by linarith only [hα_ge]
  have hs_gt2 : 2 < s := by
    apply (Real.lt_sqrt (by norm_num)).mpr
    rcases hy with ⟨hqm1, hx2⟩ | ⟨hq1, hx3⟩
    · have hx2R : (2 : ℝ) ≤ P.p := by exact_mod_cast hx2
      dsimp [D]; rw [hqm1]; push_cast; nlinarith only [hx2R]
    · have hx3R : (3 : ℝ) ≤ P.p := by exact_mod_cast hx3
      dsimp [D]; rw [hq1]; push_cast; nlinarith only [hx3R]
  have hβ_abs : |β| ≤ 5 / 12 := by
    have h1 : |β| * α = 1 := by
      have : |α * β| = 1 := by
        rw [hprod]; rcases hy with ⟨hq', _⟩ | ⟨hq', _⟩ <;> simp [hq']
      rw [abs_mul, abs_of_pos hα_pos, mul_comm] at this
      exact this
    nlinarith only [h1, hα_ge, abs_nonneg β]
  have hs_le : s ≤ 6 / 5 * α := by
    have h1 : s ≤ α + |β| := by linarith [hdiff, neg_le_abs β]
    linarith only [h1, hβ_abs, hα_ge]
  have hx_ge : 4 / 5 * α ≤ (P.p : ℝ) := by
    have h1 : α - |β| ≤ (P.p : ℝ) := by linarith [hsum, neg_le_abs β]
    linarith only [h1, hβ_abs, hα_ge]
  -- Uniform bounds on `U_j` for `j ≥ 2`: `(4/5) * α^(j-1) ≤ U_j ≤ α^j / 2`.
  have hU_bounds (j : ℕ) (hj : 2 ≤ j) :
      4 / 5 * α ^ (j - 1) ≤ (lucasU P j : ℝ) ∧ (lucasU P j : ℝ) ≤ α ^ j / 2 := by
    have hb := lucasU_lucasV_alpha_bounds P hx1 hyabs hDint hj
    constructor
    · have h1 : (P.p : ℝ) * α ^ (j - 2) ≤ lucasU P j := hb.1
      have h2 : 4 / 5 * α ^ (j - 1) = (4 / 5 * α) * α ^ (j - 2) := by
        rw [show j - 1 = (j - 2) + 1 by omega, pow_succ']; ring
      rw [h2]
      exact (mul_le_mul_of_nonneg_right hx_ge (pow_nonneg hα_pos.le _)).trans h1
    · rcases hy with ⟨hqm1, _⟩ | ⟨hq1, _⟩
      · have h1 : (lucasU P j : ℝ) ≤ α ^ (j - 1) := hb.2.1 (by omega)
        have h2 : α ^ (j - 1) ≤ α ^ j / 2 := by
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2),
            show α ^ j = α * α ^ (j - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
          nlinarith only [hα_ge, pow_nonneg hα_pos.le (j - 1)]
        exact h1.trans h2
      · have h1 : (lucasU P j : ℝ) ≤ α ^ j / s := hb.2.2.1 (by omega)
        have h2 : α ^ j / s ≤ α ^ j / 2 :=
          div_le_div_of_nonneg_left (pow_nonneg hα_pos.le j) (by norm_num) hs_gt2.le
        exact h1.trans h2
  obtain ⟨hlow, hhigh⟩ := weighted_sum_bounds P hy hk hp
  rw [hsol] at hlow hhigh
  have hlowR : (k : ℝ) * (lucasU P k : ℝ) ^ p < (lucasU P n : ℝ) ^ q := by exact_mod_cast hlow
  have hhighR : (lucasU P n : ℝ) ^ q < 2 * (k : ℝ) * (lucasU P k : ℝ) ^ p := by exact_mod_cast hhigh
  have hn2 : 2 ≤ n := by
    by_contra! hn1
    have hn' : n = 1 := by omega
    rw [hn', show lucasU P 1 = 1 from rfl, one_pow] at hlow
    have hUk : 1 ≤ lucasU P k := (lucasU_step_ge_two_mul P hy k (by omega)).2
    have hUk_pow : 1 ≤ lucasU P k ^ p := one_le_pow₀ hUk
    nlinarith only [hlow, hUk_pow, hk]
  -- Derive the two exponential comparisons between `n * q` and `k * p`.
  have hexp_lo : (k : ℝ) * (4 / 5) ^ p * 2 ^ q * α ^ ((k - 1) * p) < α ^ (n * q) := by
    have hUk := pow_le_pow_left₀ (by positivity) (hU_bounds k (by omega)).1 p
    have hUn := pow_le_pow_left₀ (by
      have := (lucasU_step_ge_two_mul P hy n hn).2
      exact_mod_cast (show (0 : ℤ) ≤ lucasU P n by omega))
      (hU_bounds n hn2).2 q
    rw [mul_pow, ← pow_mul] at hUk
    rw [div_pow, ← pow_mul] at hUn
    have hcomb : (k : ℝ) * ((4 / 5) ^ p * α ^ ((k - 1) * p)) < α ^ (n * q) / 2 ^ q :=
      (mul_le_mul_of_nonneg_left hUk (Nat.cast_nonneg k)).trans_lt (hlowR.trans_le hUn)
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ q)] at hcomb
    linarith only [hcomb]
  have hexp_hi : α ^ ((n - 1) * q) < 2 * (k : ℝ) * (5 / 4) ^ q / 2 ^ p * α ^ (k * p) := by
    have hUn := pow_le_pow_left₀ (by positivity) (hU_bounds n hn2).1 q
    have hUk := pow_le_pow_left₀ (by
      have := (lucasU_step_ge_two_mul P hy k (by omega)).2
      exact_mod_cast (show (0 : ℤ) ≤ lucasU P k by omega)) (hU_bounds k (by omega)).2 p
    rw [mul_pow, ← pow_mul] at hUn
    rw [div_pow, ← pow_mul] at hUk
    have hcomb : (4 / 5) ^ q * α ^ ((n - 1) * q) < 2 * (k : ℝ) * (α ^ (k * p) / 2 ^ p) :=
      hUn.trans_lt (hhighR.trans_le (mul_le_mul_of_nonneg_left hUk (by positivity)))
    have hinv : ((4 / 5 : ℝ) ^ q)⁻¹ = (5 / 4) ^ q := by rw [← inv_pow]; norm_num
    have hmul := mul_lt_mul_of_pos_left hcomb (by positivity : (0 : ℝ) < (5 / 4) ^ q)
    have hcancel : (5 / 4 : ℝ) ^ q * (4 / 5) ^ q = 1 := by rw [← mul_pow]; norm_num
    calc α ^ ((n - 1) * q) = (5 / 4) ^ q * (4 / 5) ^ q * α ^ ((n - 1) * q) := by
          rw [hcancel, one_mul]
      _ = (5 / 4) ^ q * ((4 / 5) ^ q * α ^ ((n - 1) * q)) := by ring
      _ < (5 / 4) ^ q * (2 * (k : ℝ) * (α ^ (k * p) / 2 ^ p)) := hmul
      _ = 2 * (k : ℝ) * (5 / 4) ^ q / 2 ^ p * α ^ (k * p) := by ring
  -- Quick helper: `(k - 1) * p ≤ n * q` always, and `<` when `k ≥ 35`.
  have hkp_le_nq : (k - 1) * p ≤ n * q := by
    by_contra! hgt
    have h1 : (1 : ℝ) < (k : ℝ) * (4 / 5) ^ p * 2 ^ q * α := by
      have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
      have h45 : (4 / 5 : ℝ) ^ 11 ≤ (4 / 5) ^ p :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hp11
      have h2q : (2 : ℝ) ≤ 2 ^ q := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) hq
      have hconst : (1 : ℝ) < 3 * (4 / 5) ^ 11 * 2 * (12 / 5) := by norm_num
      have hstep1 : 3 * (4 / 5 : ℝ) ^ 11 ≤ (k : ℝ) * (4 / 5) ^ p :=
        mul_le_mul hk3 h45 (by positivity) (by positivity)
      have hstep2 : 3 * (4 / 5 : ℝ) ^ 11 * 2 ≤ (k : ℝ) * (4 / 5) ^ p * 2 ^ q :=
        mul_le_mul hstep1 h2q (by positivity) (by positivity)
      have hstep3 : 3 * (4 / 5 : ℝ) ^ 11 * 2 * (12 / 5) ≤
          (k : ℝ) * (4 / 5) ^ p * 2 ^ q * α :=
        mul_le_mul hstep2 hα_ge (by positivity) (by positivity)
      linarith only [hconst, hstep3]
    have h2 : α ^ (n * q) * α ≤ α ^ ((k - 1) * p) := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ hα_gt1.le hgt
    have h3 : α ^ (n * q) < (k : ℝ) * (4 / 5) ^ p * 2 ^ q * α ^ ((k - 1) * p) := by
      have hpos_nq : 0 < α ^ (n * q) := pow_pos hα_pos _
      calc α ^ (n * q) = 1 * α ^ (n * q) := (one_mul _).symm
        _ < ((k : ℝ) * (4 / 5) ^ p * 2 ^ q * α) * α ^ (n * q) :=
          mul_lt_mul_of_pos_right h1 hpos_nq
        _ = (k : ℝ) * (4 / 5) ^ p * 2 ^ q * (α ^ (n * q) * α) := by ring
        _ ≤ (k : ℝ) * (4 / 5) ^ p * 2 ^ q * α ^ ((k - 1) * p) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith only [hexp_lo, h3]
  have hkp_lt_nq_of_35 (hk35 : 35 ≤ k) : (k - 1) * p < n * q := by
    have h1 : (1 : ℝ) < (k : ℝ) * (4 / 5) ^ p * 2 ^ q := by
      have hk35R : (35 : ℝ) ≤ k := by exact_mod_cast hk35
      have h45 : (4 / 5 : ℝ) ^ 11 ≤ (4 / 5) ^ p :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hp11
      have h2q : (2 : ℝ) ≤ 2 ^ q := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) hq
      have hconst : (1 : ℝ) < 35 * (4 / 5) ^ 11 * 2 := by norm_num
      have hstep1 : 35 * (4 / 5 : ℝ) ^ 11 ≤ (k : ℝ) * (4 / 5) ^ p :=
        mul_le_mul hk35R h45 (by positivity) (by positivity)
      have hstep2 : 35 * (4 / 5 : ℝ) ^ 11 * 2 ≤ (k : ℝ) * (4 / 5) ^ p * 2 ^ q :=
        mul_le_mul hstep1 h2q (by positivity) (by positivity)
      linarith only [hconst, hstep2]
    have hlt : α ^ ((k - 1) * p) < α ^ (n * q) := by
      have hpos : 0 < α ^ ((k - 1) * p) := pow_pos hα_pos _
      calc α ^ ((k - 1) * p) = 1 * α ^ ((k - 1) * p) := (one_mul _).symm
        _ < ((k : ℝ) * (4 / 5) ^ p * 2 ^ q) * α ^ ((k - 1) * p) :=
          mul_lt_mul_of_pos_right h1 hpos
        _ < α ^ (n * q) := hexp_lo
    exact (pow_lt_pow_iff_right₀ hα_gt1).mp hlt
  -- Case 1: `k ≤ 36`.
  by_cases hk36 : k ≤ 36
  · left
    refine ⟨hk36, hkp_le_nq, ?_⟩
    by_contra! hge
    have hcoeff : 2 * (k : ℝ) * (5 / 4) ^ q / 2 ^ p ≤ α ^ 7 := by
      have hkR : (k : ℝ) ≤ 36 := by exact_mod_cast hk36
      have h54 : (5 / 4 : ℝ) ^ q ≤ (5 / 4) ^ 11 :=
        pow_le_pow_right₀ (by norm_num) hq11
      have h2p : (2 : ℝ) ≤ 2 ^ p := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) hp
      have hα7 : (12 / 5 : ℝ) ^ 7 ≤ α ^ 7 := pow_le_pow_left₀ (by norm_num) hα_ge 7
      have hnum : 2 * (k : ℝ) * (5 / 4) ^ q / 2 ^ p ≤ 36 * (5 / 4) ^ 11 := by
        rw [div_le_iff₀ (by positivity)]
        have h1 : 2 * (k : ℝ) * (5 / 4) ^ q ≤ 2 * 36 * (5 / 4) ^ 11 := by
          have : 2 * (k : ℝ) ≤ 2 * 36 := by linarith
          exact mul_le_mul this h54 (by positivity) (by positivity)
        nlinarith only [h1, h2p]
      have hconst : (36 : ℝ) * (5 / 4) ^ 11 ≤ (12 / 5) ^ 7 := by norm_num
      linarith only [hnum, hconst, hα7]
    have hpow : α ^ (k * p + 7) ≤ α ^ ((n - 1) * q) := pow_le_pow_right₀ hα_gt1.le hge
    rw [pow_add] at hpow
    have hpos : 0 < α ^ (k * p) := pow_pos hα_pos _
    have hcontra : 2 * (k : ℝ) * (5 / 4) ^ q / 2 ^ p * α ^ (k * p) ≤ α ^ ((n - 1) * q) := by
      calc _ ≤ α ^ 7 * α ^ (k * p) := mul_le_mul_of_nonneg_right hcoeff hpos.le
        _ = α ^ (k * p) * α ^ 7 := mul_comm _ _
        _ ≤ α ^ ((n - 1) * q) := hpow
    linarith only [hexp_hi, hcontra]
  -- Case 2: `k ≥ 37`. Combine norm lower bound with `exists_remainders_weighted_power_sum`.
  have hk37 : 37 ≤ k := by omega
  have hkp_lt : (k - 1) * p < n * q := hkp_lt_nq_of_35 (by omega)
  -- First show `p < q ∧ n ≤ 2 * q + 8` (otherwise `|ξ| * |ξbar| < 1`).
  have hcaseB : p < q ∧ n ≤ 2 * q + 8 := by
    by_contra hnot
    exact norm_caseB_contradiction P hy hn hp hq hp11 hq11 hk hsol hy_or hDint
      hα_ge hs_gt2 hβ_abs hs_le hn2 hk37 hkp_lt hexp_hi hnot
  -- Now `p < q ∧ n ≤ 2 * q + 8` and `k ≥ 37`. Prove `(n - 1) * q < k * p + 10`.
  right
  refine ⟨hcaseB.1, by omega, hcaseB.2, hkp_lt, ?_⟩
  by_contra! hge
  have hk_le : k ≤ 331 := by
    have h1 : k - 1 ≤ (k - 1) * p := Nat.le_mul_of_pos_right (k - 1) hp
    have h2 : n * q ≤ 330 := by nlinarith only [hcaseB.2, hq11]
    omega
  have hcoeff : 2 * (k : ℝ) * (5 / 4) ^ q / 2 ^ p ≤ α ^ 10 := by
    have hkR : (k : ℝ) ≤ 331 := by exact_mod_cast hk_le
    have h54 : (5 / 4 : ℝ) ^ q ≤ (5 / 4) ^ 11 := pow_le_pow_right₀ (by norm_num) hq11
    have h2p : (2 : ℝ) ≤ 2 ^ p := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) hp
    have hα10 : (12 / 5 : ℝ) ^ 10 ≤ α ^ 10 := pow_le_pow_left₀ (by norm_num) hα_ge 10
    have hnum : 2 * (k : ℝ) * (5 / 4) ^ q / 2 ^ p ≤ 331 * (5 / 4) ^ 11 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : 2 * (k : ℝ) * (5 / 4) ^ q ≤ 2 * 331 * (5 / 4) ^ 11 :=
        mul_le_mul (by linarith) h54 (by positivity) (by positivity)
      nlinarith only [h1, h2p]
    have hconst : (331 : ℝ) * (5 / 4) ^ 11 ≤ (12 / 5) ^ 10 := by norm_num
    linarith only [hnum, hconst, hα10]
  have hpow : α ^ (k * p + 10) ≤ α ^ ((n - 1) * q) := pow_le_pow_right₀ hα_gt1.le hge
  rw [pow_add] at hpow
  have hpos : 0 < α ^ (k * p) := pow_pos hα_pos _
  have hcontra : 2 * (k : ℝ) * (5 / 4) ^ q / 2 ^ p * α ^ (k * p) ≤ α ^ ((n - 1) * q) := by
    calc _ ≤ α ^ 10 * α ^ (k * p) := mul_le_mul_of_nonneg_right hcoeff hpos.le
      _ = α ^ (k * p) * α ^ 10 := mul_comm _ _
      _ ≤ α ^ ((n - 1) * q) := hpow
  linarith only [hexp_hi, hcontra]

/-! ### Section 4c: Modulo `x^2` congruences and finite modular elimination -/

private theorem lucasU_odd_modEq_sq (P : LucasSequenceParams) (i : ℕ) :
    lucasU P (2 * i + 1) ≡ (-P.q) ^ i [ZMOD P.p ^ 2] := by
  induction i with
  | zero => simp [lucasU]
  | succ i ih =>
    have hrec : lucasU P (2 * (i + 1) + 1) =
        P.p * lucasU P (2 * (i + 1)) - P.q * lucasU P (2 * i + 1) := by
      have : 2 * (i + 1) + 1 = (2 * i + 1) + 2 := by omega
      rw [this, lucasU]
      congr 2
    rw [hrec]
    have hdvd : P.p ∣ lucasU P (2 * (i + 1)) :=
      (p_dvd_lucasU_two_mul_and_lucasV_of_odd P).1 (i + 1)
    have hdvd2 : P.p ^ 2 ∣ P.p * lucasU P (2 * (i + 1)) := by
      rcases hdvd with ⟨c, hc⟩
      exact ⟨c, by rw [hc]; ring⟩
    have h0 : P.p * lucasU P (2 * (i + 1)) ≡ 0 [ZMOD P.p ^ 2] :=
      Int.modEq_zero_iff_dvd.mpr hdvd2
    have h1 := h0.sub (Int.ModEq.mul_left P.q ih)
    refine h1.trans ?_
    rw [show (0 : ℤ) - P.q * (-P.q) ^ i = (-P.q) ^ (i + 1) by rw [pow_succ']; ring]

private theorem lucasU_even_modEq_sq (P : LucasSequenceParams) (i : ℕ) :
    lucasU P (2 * i) ≡ (i : ℤ) * (-P.q) ^ (i - 1) * P.p [ZMOD P.p ^ 2] := by
  induction i with
  | zero => simp [lucasU]
  | succ i ih =>
    cases i with
    | zero => simp [lucasU]
    | succ i =>
      have hrec : lucasU P (2 * (i + 2)) =
          P.p * lucasU P (2 * (i + 1) + 1) - P.q * lucasU P (2 * (i + 1)) := by
        have : 2 * (i + 2) = 2 * (i + 1) + 2 := by omega
        rw [this, lucasU]
      rw [hrec]
      have hodd := Int.ModEq.mul_left P.p (lucasU_odd_modEq_sq P (i + 1))
      have heven := Int.ModEq.mul_left P.q ih
      have hcomb := hodd.sub heven
      refine hcomb.trans ?_
      have heq : P.p * (-P.q) ^ (i + 1) -
          P.q * (((i + 1 : ℕ) : ℤ) * (-P.q) ^ (i + 1 - 1) * P.p) =
          ((i + 2 : ℕ) : ℤ) * (-P.q) ^ (i + 2 - 1) * P.p := by
        rw [show i + 1 - 1 = i by omega, show i + 2 - 1 = i + 1 by omega, pow_succ]
        push_cast; ring
      rw [heq]

private def lucasY (yNeg : Bool) : ℤ := if yNeg then -1 else 1

private def S_val (k p : ℕ) (yNeg : Bool) : ℤ :=
  if yNeg || p % 2 == 0 then Int.ofNat ((k + 1) / 2) ^ 2
  else (-1 : ℤ) ^ ((k + 1) / 2 - 1) * Int.ofNat ((k + 1) / 2)

private def T_val (k : ℕ) (yNeg : Bool) : ℤ :=
  match k with
  | 0 => 0
  | k + 1 =>
    T_val k yNeg +
      if (k + 1) % 2 = 0 then
        ((k + 1 : ℕ) : ℤ) * (((k + 1) / 2 : ℕ) : ℤ) * (-lucasY yNeg) ^ ((k + 1) / 2 - 1)
      else 0

private def rhs_val (n q : ℕ) (yNeg : Bool) : ℤ :=
  if n % 2 = 1 then ((-lucasY yNeg) ^ (n / 2)) ^ q else 0

private theorem S_val_step (k p : ℕ) (yNeg : Bool) :
    S_val (k + 1) p yNeg =
      S_val k p yNeg +
        if (k + 1) % 2 = 1 then
          ((k + 1 : ℕ) : ℤ) * ((-lucasY yNeg) ^ ((k + 1) / 2)) ^ p
        else 0 := by
  unfold S_val
  set m : ℕ := (k + 1) / 2
  by_cases hodd : (k + 1) % 2 = 1
  · have hm : (k + 1 + 1) / 2 = m + 1 := by dsimp [m]; omega
    have hk_eq : k + 1 = 2 * m + 1 := by dsimp [m]; omega
    simp only [hodd, ↓reduceIte, hm, Int.ofNat_eq_natCast]
    by_cases hflag : (yNeg || p % 2 == 0) = true
    · simp only [hflag, ↓reduceIte]
      have hpow : ((-lucasY yNeg) ^ m) ^ p = 1 := by
        cases yNeg
        · simp only [Bool.false_or, beq_iff_eq] at hflag
          simp only [lucasY, Bool.false_eq_true, ↓reduceIte]
          rw [← pow_mul, mul_comm, pow_mul]
          have hpe : Even p := Nat.even_iff.mpr hflag
          rw [hpe.neg_one_pow, one_pow]
        · simp [lucasY]
      rw [hpow, mul_one]
      have hk_cast : ((k + 1 : ℕ) : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hk_eq
      rw [hk_cast]; push_cast; ring
    · simp only [hflag, Bool.false_eq_true, ↓reduceIte]
      have hyF : yNeg = false := by
        cases yNeg
        · rfl
        · simp at hflag
      have hpOdd : Odd p := by
        rw [Nat.odd_iff]
        rw [hyF] at hflag
        simp only [Bool.false_or, beq_iff_eq] at hflag
        omega
      have hpow : ((-lucasY yNeg) ^ m) ^ p = (-1 : ℤ) ^ m := by
        rw [hyF]; simp only [lucasY, Bool.false_eq_true, ↓reduceIte]
        rw [← pow_mul, mul_comm, pow_mul, hpOdd.neg_one_pow]
      rw [hpow]
      have hk_cast : ((k + 1 : ℕ) : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hk_eq
      rw [hk_cast, Nat.add_sub_cancel]
      cases m with
      | zero => simp
      | succ m' =>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
        ring
  · have hm : (k + 1 + 1) / 2 = m := by dsimp [m]; omega
    simp only [hodd, ↓reduceIte, hm, add_zero]

private theorem S_val_sub_rhs_bounds {k n p q : ℕ} (hk : 3 ≤ k) (yNeg : Bool) :
    S_val k p yNeg - rhs_val n q yNeg ≠ 0 ∧
      (S_val k p yNeg - rhs_val n q yNeg).natAbs < ((k + 1) / 2 + 1) * ((k + 1) / 2 + 1) := by
  set m : ℕ := (k + 1) / 2
  have hm2 : 2 ≤ m := by dsimp [m]; omega
  have hmZ : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm2
  have hS_lo : 2 ≤ |S_val k p yNeg| := by
    dsimp [S_val]
    change 2 ≤ |if (yNeg || p % 2 == 0) = true then (m : ℤ) ^ 2 else (-1 : ℤ) ^ (m - 1) * (m : ℤ)|
    split_ifs
    · rw [abs_of_nonneg (sq_nonneg _)]; nlinarith only [hmZ]
    · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact hmZ
  have hS_hi : |S_val k p yNeg| ≤ (m : ℤ) ^ 2 := by
    dsimp [S_val]
    change |if (yNeg || p % 2 == 0) = true then (m : ℤ) ^ 2 else (-1 : ℤ) ^ (m - 1) * (m : ℤ)| ≤ _
    split_ifs
    · rw [abs_of_nonneg (sq_nonneg _)]
    · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      nlinarith only [hmZ]
  have hr : |rhs_val n q yNeg| ≤ 1 := by
    dsimp [rhs_val]
    split_ifs
    · rw [abs_pow, abs_pow, abs_neg]
      have hy : |lucasY yNeg| = 1 := by cases yNeg <;> simp [lucasY]
      rw [hy, one_pow, one_pow]
    · simp
  refine ⟨?_, ?_⟩
  · intro h0
    have heq : S_val k p yNeg = rhs_val n q yNeg := sub_eq_zero.mp h0
    rw [heq] at hS_lo
    linarith only [hS_lo, hr]
  · have habs : |S_val k p yNeg - rhs_val n q yNeg| ≤ (m : ℤ) ^ 2 + 1 := by
      calc |S_val k p yNeg - rhs_val n q yNeg|
          ≤ |S_val k p yNeg| + |rhs_val n q yNeg| := abs_sub _ _
        _ ≤ (m : ℤ) ^ 2 + 1 := by linarith only [hS_hi, hr]
    have hltZ : ((S_val k p yNeg - rhs_val n q yNeg).natAbs : ℤ) <
        ((m + 1 : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]
      push_cast
      nlinarith only [habs, hmZ]
    exact_mod_cast hltZ

private theorem sum_mod_x (P : LucasSequenceParams) (yNeg : Bool) (hy : P.q = lucasY yNeg)
    (k p : ℕ) (hp : 0 < p) :
    ∑ j ∈ Finset.Icc 1 k, (j : ℤ) * lucasU P j ^ p ≡ S_val k p yNeg [ZMOD P.p] := by
  induction k with
  | zero => simp [S_val]
  | succ k ih =>
    rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), add_comm, S_val_step]
    refine ih.add ?_
    by_cases hodd : (k + 1) % 2 = 1
    · simp only [hodd, ↓reduceIte]
      have hk_eq : k + 1 = 2 * ((k + 1) / 2) + 1 := by omega
      have hU : lucasU P (k + 1) ≡ (-lucasY yNeg) ^ ((k + 1) / 2) [ZMOD P.p] := by
        have h := (lucasU_odd_modEq_sq P ((k + 1) / 2)).of_dvd ⟨P.p, sq P.p⟩
        rwa [← hk_eq, hy] at h
      exact Int.ModEq.mul_left _ (hU.pow p)
    · simp only [hodd, ↓reduceIte]
      have hk_eq : k + 1 = 2 * ((k + 1) / 2) := by omega
      have hdvd : P.p ∣ lucasU P (k + 1) := by
        rw [hk_eq]; exact (p_dvd_lucasU_two_mul_and_lucasV_of_odd P).1 ((k + 1) / 2)
      have hdvd_p : P.p ∣ ((k + 1 : ℕ) : ℤ) * lucasU P (k + 1) ^ p :=
        dvd_mul_of_dvd_right (dvd_pow hdvd hp.ne') _
      exact Int.modEq_zero_iff_dvd.mpr hdvd_p

private theorem sum_mod_x_sq (P : LucasSequenceParams) (yNeg : Bool) (hy : P.q = lucasY yNeg)
    (k p : ℕ) (hp : 2 ≤ p) :
    ∑ j ∈ Finset.Icc 1 k, (j : ℤ) * lucasU P j ^ p ≡ S_val k p yNeg [ZMOD P.p ^ 2] := by
  induction k with
  | zero => simp [S_val]
  | succ k ih =>
    rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), add_comm, S_val_step]
    refine ih.add ?_
    by_cases hodd : (k + 1) % 2 = 1
    · simp only [hodd, ↓reduceIte]
      have hk_eq : k + 1 = 2 * ((k + 1) / 2) + 1 := by omega
      have hU : lucasU P (k + 1) ≡ (-lucasY yNeg) ^ ((k + 1) / 2) [ZMOD P.p ^ 2] := by
        have h := lucasU_odd_modEq_sq P ((k + 1) / 2)
        rwa [← hk_eq, hy] at h
      exact Int.ModEq.mul_left _ (hU.pow p)
    · simp only [hodd, ↓reduceIte]
      have hk_eq : k + 1 = 2 * ((k + 1) / 2) := by omega
      have hdvd : P.p ∣ lucasU P (k + 1) := by
        rw [hk_eq]; exact (p_dvd_lucasU_two_mul_and_lucasV_of_odd P).1 ((k + 1) / 2)
      have hdvd2 : P.p ^ 2 ∣ lucasU P (k + 1) ^ p := by
        calc P.p ^ 2 ∣ lucasU P (k + 1) ^ 2 := pow_dvd_pow_of_dvd hdvd 2
          _ ∣ lucasU P (k + 1) ^ p := pow_dvd_pow _ hp
      exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hdvd2 _)

private theorem sum_mod_x_sq_one (P : LucasSequenceParams) (yNeg : Bool) (hy : P.q = lucasY yNeg)
    (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 k, (j : ℤ) * lucasU P j ^ 1 ≡
      S_val k 1 yNeg + P.p * T_val k yNeg [ZMOD P.p ^ 2] := by
  induction k with
  | zero => simp [S_val, T_val]
  | succ k ih =>
    rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), add_comm, S_val_step, T_val]
    have hre : S_val k 1 yNeg +
        (if (k + 1) % 2 = 1 then
          ((k + 1 : ℕ) : ℤ) * ((-lucasY yNeg) ^ ((k + 1) / 2)) ^ 1 else 0) +
        P.p * (T_val k yNeg +
          if (k + 1) % 2 = 0 then
            ((k + 1 : ℕ) : ℤ) * (((k + 1) / 2 : ℕ) : ℤ) * (-lucasY yNeg) ^ ((k + 1) / 2 - 1)
          else 0) =
        (S_val k 1 yNeg + P.p * T_val k yNeg) +
        ((if (k + 1) % 2 = 1 then
          ((k + 1 : ℕ) : ℤ) * ((-lucasY yNeg) ^ ((k + 1) / 2)) ^ 1 else 0) +
         P.p * (if (k + 1) % 2 = 0 then
            ((k + 1 : ℕ) : ℤ) * (((k + 1) / 2 : ℕ) : ℤ) * (-lucasY yNeg) ^ ((k + 1) / 2 - 1)
          else 0)) := by ring
    rw [hre]
    refine ih.add ?_
    split_ifs with hodd heven
    · omega
    · simp only [mul_zero, add_zero, pow_one]
      have hk_eq : k + 1 = 2 * ((k + 1) / 2) + 1 := by omega
      have hU : lucasU P (k + 1) ≡ (-lucasY yNeg) ^ ((k + 1) / 2) [ZMOD P.p ^ 2] := by
        have h := lucasU_odd_modEq_sq P ((k + 1) / 2)
        rwa [← hk_eq, hy] at h
      exact Int.ModEq.mul_left _ hU
    · simp only [zero_add, pow_one]
      have hk_eq : k + 1 = 2 * ((k + 1) / 2) := by omega
      have hU : lucasU P (k + 1) ≡
          (((k + 1) / 2 : ℕ) : ℤ) * (-lucasY yNeg) ^ ((k + 1) / 2 - 1) * P.p [ZMOD P.p ^ 2] := by
        have h := lucasU_even_modEq_sq P ((k + 1) / 2)
        rwa [← hk_eq, hy] at h
      have hmul := Int.ModEq.mul_left ((k + 1 : ℕ) : ℤ) hU
      refine hmul.trans ?_
      rw [show ((k + 1 : ℕ) : ℤ) *
            ((((k + 1) / 2 : ℕ) : ℤ) * (-lucasY yNeg) ^ ((k + 1) / 2 - 1) * P.p) =
          P.p * (((k + 1 : ℕ) : ℤ) * (((k + 1) / 2 : ℕ) : ℤ) *
            (-lucasY yNeg) ^ ((k + 1) / 2 - 1)) by ring]
    · omega

private theorem rhs_mod_x (P : LucasSequenceParams) (yNeg : Bool) (hy : P.q = lucasY yNeg)
    (n q : ℕ) (hq : 0 < q) :
    lucasU P n ^ q ≡ rhs_val n q yNeg [ZMOD P.p] := by
  dsimp [rhs_val]
  by_cases hodd : n % 2 = 1
  · simp only [hodd, ↓reduceIte]
    have hn_eq : n = 2 * (n / 2) + 1 := by omega
    have hU : lucasU P n ≡ (-lucasY yNeg) ^ (n / 2) [ZMOD P.p] := by
      have h := (lucasU_odd_modEq_sq P (n / 2)).of_dvd ⟨P.p, sq P.p⟩
      rwa [← hn_eq, hy] at h
    exact hU.pow q
  · simp only [hodd, ↓reduceIte]
    have hn_eq : n = 2 * (n / 2) := by omega
    have hdvd : P.p ∣ lucasU P n := by
      rw [hn_eq]; exact (p_dvd_lucasU_two_mul_and_lucasV_of_odd P).1 (n / 2)
    exact Int.modEq_zero_iff_dvd.mpr (dvd_pow hdvd hq.ne')

private theorem rhs_mod_x_sq (P : LucasSequenceParams) (yNeg : Bool) (hy : P.q = lucasY yNeg)
    (n q : ℕ) (hq : 2 ≤ q) :
    lucasU P n ^ q ≡ rhs_val n q yNeg [ZMOD P.p ^ 2] := by
  dsimp [rhs_val]
  by_cases hodd : n % 2 = 1
  · simp only [hodd, ↓reduceIte]
    have hn_eq : n = 2 * (n / 2) + 1 := by omega
    have hU : lucasU P n ≡ (-lucasY yNeg) ^ (n / 2) [ZMOD P.p ^ 2] := by
      have h := lucasU_odd_modEq_sq P (n / 2)
      rwa [← hn_eq, hy] at h
    exact hU.pow q
  · simp only [hodd, ↓reduceIte]
    have hn_eq : n = 2 * (n / 2) := by omega
    have hdvd : P.p ∣ lucasU P n := by
      rw [hn_eq]; exact (p_dvd_lucasU_two_mul_and_lucasV_of_odd P).1 (n / 2)
    have hdvd2 : P.p ^ 2 ∣ lucasU P n ^ q :=
      (pow_dvd_pow_of_dvd hdvd 2).trans (pow_dvd_pow _ hq)
    exact Int.modEq_zero_iff_dvd.mpr hdvd2

private def rT_val (n : ℕ) (yNeg : Bool) : ℤ :=
  if n % 2 = 0 then ((n / 2 : ℕ) : ℤ) * (-lucasY yNeg) ^ (n / 2 - 1) else 0

private theorem rhs_mod_x_sq_one (P : LucasSequenceParams) (yNeg : Bool) (hy : P.q = lucasY yNeg)
    (n : ℕ) :
    lucasU P n ^ 1 ≡ rhs_val n 1 yNeg + P.p * rT_val n yNeg [ZMOD P.p ^ 2] := by
  dsimp [rhs_val, rT_val]
  rw [pow_one]
  split_ifs with hodd heven
  · omega
  · simp only [mul_zero, add_zero, pow_one]
    have hn_eq : n = 2 * (n / 2) + 1 := by omega
    have h := lucasU_odd_modEq_sq P (n / 2)
    rwa [← hn_eq, hy] at h
  · simp only [zero_add]
    have hn_eq : n = 2 * (n / 2) := by omega
    have h := lucasU_even_modEq_sq P (n / 2)
    rw [← hn_eq, hy] at h
    refine h.trans ?_
    have hdiv : ((n / 2 : ℕ) : ℤ) = (n : ℤ) / 2 := Int.natCast_ediv n 2
    rw [← hdiv]
    rw [show (((n / 2 : ℕ) : ℤ) * (-lucasY yNeg) ^ (n / 2 - 1) * P.p) =
      P.p * (((n / 2 : ℕ) : ℤ) * (-lucasY yNeg) ^ (n / 2 - 1)) by ring]
  · omega

private theorem lucasU_mod2_of_even (P : LucasSequenceParams) (hy : P.q = 1 ∨ P.q = -1)
    (hx : (2 : ℤ) ∣ P.p) (j : ℕ) :
    lucasU P j ≡ (j : ℤ) [ZMOD 2] := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    match j with
    | 0 => simp [lucasU]
    | 1 => simp [lucasU]
    | j + 2 =>
      rw [lucasU]
      have h0 : P.p * lucasU P (j + 1) ≡ 0 [ZMOD 2] :=
        Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hx _)
      have hq : P.q ≡ -1 [ZMOD 2] := by
        rcases hy with h1 | h1
        · rw [h1]; decide
        · rw [h1]
      have hj := ih j (by omega)
      have h1 := h0.sub (hq.mul hj)
      refine h1.trans ?_
      rw [Int.modEq_iff_dvd]
      refine ⟨1, ?_⟩
      push_cast; ring

private theorem lucasU_mod2_of_odd (P : LucasSequenceParams) (hy : P.q = 1 ∨ P.q = -1)
    (hx : ¬ (2 : ℤ) ∣ P.p) (j : ℕ) :
    lucasU P j ≡ (if j % 3 = 0 then (0 : ℤ) else 1) [ZMOD 2] := by
  have hp1 : P.p ≡ 1 [ZMOD 2] := by
    rw [Int.ModEq]; omega
  have hq1 : P.q ≡ 1 [ZMOD 2] := by
    rcases hy with h1 | h1
    · rw [h1]
    · rw [h1]; decide
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    match j with
    | 0 => simp [lucasU]
    | 1 => simp [lucasU]
    | 2 =>
      simp only [lucasU, mul_one, mul_zero, sub_zero, Nat.reduceMod,
        OfNat.ofNat_ne_zero, ↓reduceIte]
      exact hp1
    | j + 3 =>
      have hrec1 : lucasU P (j + 3) = P.p * lucasU P (j + 2) - P.q * lucasU P (j + 1) := by
        rw [show j + 3 = (j + 1) + 2 by omega, lucasU]
      have hrec2 : lucasU P (j + 2) = P.p * lucasU P (j + 1) - P.q * lucasU P j := rfl
      have hmod : lucasU P (j + 3) ≡ lucasU P j [ZMOD 2] := by
        rw [hrec1, hrec2]
        have h1 := (hp1.mul ((hp1.mul (Int.ModEq.refl (lucasU P (j + 1)))).sub
          (hq1.mul (Int.ModEq.refl (lucasU P j))))).sub
          (hq1.mul (Int.ModEq.refl (lucasU P (j + 1))))
        refine h1.trans ?_
        rw [Int.modEq_iff_dvd]
        exact ⟨lucasU P j, by ring⟩
      have hih := ih j (by omega)
      have h3 : (j + 3) % 3 = j % 3 := by omega
      rw [h3]
      exact hmod.trans hih

private def mod2Ok (x k n : ℕ) : Bool :=
  if x % 2 == 0 then ((k + 1) / 2) % 2 == n % 2
  else (decide (1 ≤ k % 6 ∧ k % 6 ≤ 4)) == (n % 3 != 0)

private theorem mod2Ok_eq_true_of_sol (P : LucasSequenceParams) (x k n p q : ℕ)
    (hx : P.p = x) (hy : P.q = 1 ∨ P.q = -1) (hp : 0 < p) (hq : 0 < q)
    (hsol : ∑ j ∈ Finset.Icc 1 k, (j : ℤ) * lucasU P j ^ p = lucasU P n ^ q) :
    mod2Ok x k n = true := by
  dsimp [mod2Ok]
  by_cases hev : x % 2 = 0
  · simp only [hev, beq_self_eq_true, ↓reduceIte, beq_iff_eq]
    have hx2 : (2 : ℤ) ∣ P.p := by rw [hx]; exact_mod_cast Nat.dvd_of_mod_eq_zero hev
    have hL_all : ∀ m : ℕ,
        ∑ j ∈ Finset.Icc 1 m, (j : ℤ) * lucasU P j ^ p ≡ (((m + 1) / 2 : ℕ) : ℤ) [ZMOD 2] := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp), add_comm]
        have hU := lucasU_mod2_of_even P hy hx2 (m + 1)
        have hterm : ((m + 1 : ℕ) : ℤ) * lucasU P (m + 1) ^ p ≡
            ((m + 1 : ℕ) : ℤ) ^ (p + 1) [ZMOD 2] := by
          rw [pow_succ']
          exact Int.ModEq.mul_left _ (hU.pow p)
        refine (ih.add hterm).trans ?_
        rw [Int.modEq_iff_dvd]
        by_cases hodd : (m + 1) % 2 = 1
        · have hm : (m + 1 + 1) / 2 = (m + 1) / 2 + 1 := by omega
          have hpow : ((m + 1 : ℕ) : ℤ) ^ (p + 1) ≡ 1 [ZMOD 2] := by
            have h1 : ((m + 1 : ℕ) : ℤ) ≡ 1 [ZMOD 2] := by rw [Int.ModEq]; omega
            simpa using h1.pow (p + 1)
          rw [hm, Nat.cast_add, Nat.cast_one]
          have hd := Int.modEq_iff_dvd.mp hpow
          rcases hd with ⟨c, hc⟩
          exact ⟨c, by linarith only [hc]⟩
        · have hm : (m + 1 + 1) / 2 = (m + 1) / 2 := by omega
          have hpow : (2 : ℤ) ∣ ((m + 1 : ℕ) : ℤ) ^ (p + 1) :=
            dvd_pow (by exact_mod_cast (show 2 ∣ m + 1 by omega)) (by omega)
          rw [hm]
          rcases hpow with ⟨c, hc⟩
          exact ⟨-c, by linarith only [hc]⟩
    have hL := hL_all k
    have hR : lucasU P n ^ q ≡ (n : ℤ) [ZMOD 2] := by
      have hU := (lucasU_mod2_of_even P hy hx2 n).pow q
      refine hU.trans ?_
      by_cases hodd : n % 2 = 1
      · have h1 : (n : ℤ) ≡ 1 [ZMOD 2] := by rw [Int.ModEq]; omega
        exact (by simpa using h1.pow q : (n : ℤ) ^ q ≡ 1 [ZMOD 2]).trans h1.symm
      · have h0 : (n : ℤ) ≡ 0 [ZMOD 2] := by rw [Int.ModEq]; omega
        have h0q : (n : ℤ) ^ q ≡ 0 [ZMOD 2] := by simpa [zero_pow hq.ne'] using h0.pow q
        exact h0q.trans h0.symm
    rw [hsol] at hL
    have hcomb := Int.ModEq.eq (hL.symm.trans hR)
    omega
  · have hbeq : (x % 2 == 0) = false := by simp [hev]
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    have hx2 : ¬ (2 : ℤ) ∣ P.p := by
      rw [hx]; intro h
      have h2x : 2 ∣ x := Int.ofNat_dvd.mp h
      omega
    have hL_all : ∀ m : ℕ, ∑ j ∈ Finset.Icc 1 m, (j : ℤ) * lucasU P j ^ p ≡
        (if 1 ≤ m % 6 ∧ m % 6 ≤ 4 then (1 : ℤ) else 0) [ZMOD 2] := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp), add_comm]
        have hU := lucasU_mod2_of_odd P hy hx2 (m + 1)
        have hUp : lucasU P (m + 1) ^ p ≡
            (if (m + 1) % 3 = 0 then (0 : ℤ) else 1) [ZMOD 2] := by
          have h1 := hU.pow p
          split_ifs at h1 ⊢
          · simpa [zero_pow hp.ne'] using h1
          · simpa using h1
        have hterm := Int.ModEq.mul_left ((m + 1 : ℕ) : ℤ) hUp
        refine (ih.add hterm).trans ?_
        rw [Int.ModEq]
        have hr : m % 6 < 6 := Nat.mod_lt m (by omega)
        rcases (show m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 by
          omega) with h | h | h | h | h | h
        · have h1 : (m + 1) % 6 = 1 := by omega
          have h3 : (m + 1) % 3 = 1 := by omega
          simp [h, h1, h3]; omega
        · have h1 : (m + 1) % 6 = 2 := by omega
          have h3 : (m + 1) % 3 = 2 := by omega
          simp [h, h1, h3]; omega
        · have h1 : (m + 1) % 6 = 3 := by omega
          have h3 : (m + 1) % 3 = 0 := by omega
          simp [h, h1, h3]
        · have h1 : (m + 1) % 6 = 4 := by omega
          have h3 : (m + 1) % 3 = 1 := by omega
          simp [h, h1, h3]; omega
        · have h1 : (m + 1) % 6 = 5 := by omega
          have h3 : (m + 1) % 3 = 2 := by omega
          simp [h, h1, h3]; omega
        · have h1 : (m + 1) % 6 = 0 := by omega
          have h3 : (m + 1) % 3 = 0 := by omega
          simp [h, h1, h3]
    have hL := hL_all k
    have hR : lucasU P n ^ q ≡ (if n % 3 = 0 then (0 : ℤ) else 1) [ZMOD 2] := by
      have h1 := (lucasU_mod2_of_odd P hy hx2 n).pow q
      split_ifs at h1 ⊢
      · simpa [zero_pow hq.ne'] using h1
      · simpa using h1
    rw [hsol] at hL
    have hcomb := Int.ModEq.eq (hL.symm.trans hR)
    by_cases h1 : 1 ≤ k % 6 ∧ k % 6 ≤ 4
    · by_cases h2 : n % 3 = 0 <;> simp_all
    · by_cases h2 : n % 3 = 0
      · simp_all; omega
      · simp_all

private def powLtAux (base bound : ℕ) : ℕ → ℕ → Bool
  | 0, acc => acc < bound
  | e + 1, acc => if bound ≤ acc then false else powLtAux base bound e (acc * base)

private theorem powLtAux_spec (base bound : ℕ) (hbase : 1 ≤ base) :
    ∀ e acc, powLtAux base bound e acc = false → bound ≤ acc * base ^ e
  | 0, acc, h => by
    simp only [powLtAux, decide_eq_false_iff_not, not_lt] at h
    simpa using h
  | e + 1, acc, h => by
    simp only [powLtAux] at h
    by_cases hle : bound ≤ acc
    · calc bound ≤ acc := hle
        _ = acc * 1 := (mul_one acc).symm
        _ ≤ acc * base ^ (e + 1) := Nat.mul_le_mul_left acc (Nat.one_le_pow _ _ hbase)
    · simp only [hle, ↓reduceIte] at h
      have ih := powLtAux_spec base bound hbase e (acc * base) h
      rwa [mul_assoc, ← pow_succ'] at ih

private def sizeOk (x k n p q : ℕ) : Bool :=
  x * x < 3 * p * (k - 1) ||
    (p * (k - 1) < q * (n - 1) && powLtAux (x - 1) (6 * k) (q * (n - 1) - p * (k - 1)) 1)

private theorem sizeOk_eq_true_of_sol (P : LucasSequenceParams)
    (hy : (P.q = -1 ∧ 2 ≤ P.p) ∨ (P.q = 1 ∧ 3 ≤ P.p)) {x n k p q : ℕ}
    (hx : P.p = x) (hn : 0 < n) (hp : 0 < p) (hq : 0 < q) (hk : 3 ≤ k)
    (hsol : ∑ j ∈ Finset.Icc 1 k, (j : ℤ) * lucasU P j ^ p = lucasU P n ^ q) :
    sizeOk x k n p q = true := by
  have hx2 : 2 ≤ x := by rcases hy with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hbound := param_size_bound P hy hn hp hq hk hsol
  dsimp [sizeOk]
  rw [Bool.or_eq_true]
  rcases hbound with hsmall | ⟨hlt, hpow⟩
  · left
    rw [decide_eq_true_eq]
    rw [hx, sq] at hsmall
    exact_mod_cast hsmall
  · right
    rw [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hlt, ?_⟩
    by_contra hfalse
    have hf : powLtAux (x - 1) (6 * k) (q * (n - 1) - p * (k - 1)) 1 = false := by
      cases h : powLtAux (x - 1) (6 * k) (q * (n - 1) - p * (k - 1)) 1
      · rfl
      · exact False.elim (hfalse h)
    have hge := powLtAux_spec (x - 1) (6 * k) (by omega) (q * (n - 1) - p * (k - 1)) 1 hf
    rw [one_mul] at hge
    have hgeZ : 6 * (k : ℤ) ≤ (P.p - 1) ^ (q * (n - 1) - p * (k - 1)) := by
      rw [hx]
      have hsub : ((x - 1 : ℕ) : ℤ) = (x : ℤ) - 1 := by omega
      rw [← hsub]
      exact_mod_cast hge
    omega

private def MOD : ℕ := 1000000007

private theorem MOD_pos : 0 < MOD := by decide

private def powMod (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => a % MOD
  | 2 => (a * a) % MOD
  | 3 => (a * a % MOD * a) % MOD
  | 4 => let a2 := (a * a) % MOD; (a2 * a2) % MOD
  | 5 => let a2 := (a * a) % MOD; ((a2 * a2) % MOD * a) % MOD
  | 6 => let a2 := (a * a) % MOD; ((a2 * a2) % MOD * a2) % MOD
  | 7 => let a2 := (a * a) % MOD; let a4 := (a2 * a2) % MOD; ((a4 * a2) % MOD * a) % MOD
  | 8 => let a2 := (a * a) % MOD; let a4 := (a2 * a2) % MOD; (a4 * a4) % MOD
  | 9 => let a2 := (a * a) % MOD; let a4 := (a2 * a2) % MOD; ((a4 * a4) % MOD * a) % MOD
  | 10 => let a2 := (a * a) % MOD; let a4 := (a2 * a2) % MOD; ((a4 * a4) % MOD * a2) % MOD
  | 11 =>
    let a2 := (a * a) % MOD; let a4 := (a2 * a2) % MOD
    (((a4 * a4) % MOD * a2) % MOD * a) % MOD
  | e + 1 => (powMod a e * a) % MOD

private theorem powMod_lt (a e : ℕ) : powMod a e < MOD := by
  match e with
  | 0 => simp [powMod, MOD]
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | _ + 12 =>
    exact Nat.mod_lt _ MOD_pos

private theorem nat_mod_modEq (n : ℕ) : ((n % MOD : ℕ) : ℤ) ≡ (n : ℤ) [ZMOD (MOD : ℤ)] := by
  rw [Int.natCast_emod]; exact Int.mod_modEq _ _

private theorem powMod_modEq (a e : ℕ) (x : ℤ) (hx : (a : ℤ) ≡ x [ZMOD (MOD : ℤ)]) :
    (powMod a e : ℤ) ≡ x ^ e [ZMOD (MOD : ℤ)] := by
  have h2 : (((a * a) % MOD : ℕ) : ℤ) ≡ x ^ 2 [ZMOD (MOD : ℤ)] := by
    refine (nat_mod_modEq _).trans ?_
    rw [Nat.cast_mul, sq]; exact hx.mul hx
  have h4 : (((((a * a) % MOD) * ((a * a) % MOD)) % MOD : ℕ) : ℤ) ≡ x ^ 4 [ZMOD (MOD : ℤ)] := by
    refine (nat_mod_modEq _).trans ?_
    rw [Nat.cast_mul, show x ^ 4 = x ^ 2 * x ^ 2 by ring]; exact h2.mul h2
  match e with
  | 0 => simp [powMod]
  | 1 => simpa [powMod] using (nat_mod_modEq a).trans hx
  | 2 => exact h2
  | 3 =>
    refine (nat_mod_modEq _).trans ?_
    rw [Nat.cast_mul, show x ^ 3 = x ^ 2 * x by ring]; exact h2.mul hx
  | 4 => exact h4
  | 5 =>
    refine (nat_mod_modEq _).trans ?_
    rw [Nat.cast_mul, show x ^ 5 = x ^ 4 * x by ring]; exact h4.mul hx
  | 6 =>
    refine (nat_mod_modEq _).trans ?_
    rw [Nat.cast_mul, show x ^ 6 = x ^ 4 * x ^ 2 by ring]; exact h4.mul h2
  | 7 =>
    refine (nat_mod_modEq _).trans ?_
    rw [Nat.cast_mul, show x ^ 7 = (x ^ 4 * x ^ 2) * x by ring]
    exact ((nat_mod_modEq _).trans (by rw [Nat.cast_mul]; exact h4.mul h2)).mul hx
  | 8 =>
    refine (nat_mod_modEq _).trans ?_
    rw [Nat.cast_mul, show x ^ 8 = x ^ 4 * x ^ 4 by ring]; exact h4.mul h4
  | 9 =>
    refine (nat_mod_modEq _).trans ?_
    rw [Nat.cast_mul, show x ^ 9 = (x ^ 4 * x ^ 4) * x by ring]
    exact ((nat_mod_modEq _).trans (by rw [Nat.cast_mul]; exact h4.mul h4)).mul hx
  | 10 =>
    refine (nat_mod_modEq _).trans ?_
    rw [Nat.cast_mul, show x ^ 10 = (x ^ 4 * x ^ 4) * x ^ 2 by ring]
    exact ((nat_mod_modEq _).trans (by rw [Nat.cast_mul]; exact h4.mul h4)).mul h2
  | 11 =>
    refine (nat_mod_modEq _).trans ?_
    rw [Nat.cast_mul, show x ^ 11 = ((x ^ 4 * x ^ 4) * x ^ 2) * x by ring]
    have h8 : (((((a * a) % MOD * ((a * a) % MOD)) % MOD *
        ((a * a) % MOD * ((a * a) % MOD) % MOD)) % MOD : ℕ) : ℤ) ≡
        x ^ 4 * x ^ 4 [ZMOD (MOD : ℤ)] :=
      (nat_mod_modEq _).trans (by rw [Nat.cast_mul]; exact h4.mul h4)
    have h10 : ((((((a * a) % MOD * ((a * a) % MOD)) % MOD *
        ((a * a) % MOD * ((a * a) % MOD) % MOD)) % MOD * ((a * a) % MOD)) % MOD : ℕ) : ℤ) ≡
        (x ^ 4 * x ^ 4) * x ^ 2 [ZMOD (MOD : ℤ)] :=
      (nat_mod_modEq _).trans (by rw [Nat.cast_mul]; exact h8.mul h2)
    exact h10.mul hx
  | e + 12 =>
    simp only [powMod]
    refine (nat_mod_modEq _).trans ?_
    rw [Nat.cast_mul, show x ^ (e + 12) = x ^ (e + 11) * x by rw [pow_succ]]
    exact (powMod_modEq a (e + 11) x hx).mul hx

private def lucasStep (x : ℕ) (yNeg : Bool) (u0 u1 : ℕ) : ℕ :=
  if yNeg then (x * u1 + u0) % MOD else (x * u1 + MOD - u0 % MOD) % MOD

private theorem lucasStep_modEq (P : LucasSequenceParams) (x : ℕ) (yNeg : Bool)
    (hx : P.p = x) (hy : P.q = lucasY yNeg) (u0 u1 : ℕ) (j : ℕ)
    (h0 : (u0 : ℤ) ≡ lucasU P j [ZMOD (MOD : ℤ)])
    (h1 : (u1 : ℤ) ≡ lucasU P (j + 1) [ZMOD (MOD : ℤ)]) :
    (lucasStep x yNeg u0 u1 : ℤ) ≡ lucasU P (j + 2) [ZMOD (MOD : ℤ)] := by
  rw [lucasU, hx, hy]
  dsimp [lucasStep]
  cases yNeg
  · simp only [Bool.false_eq_true, ↓reduceIte, lucasY, one_mul]
    have hlt : u0 % MOD ≤ MOD := le_of_lt (Nat.mod_lt u0 MOD_pos)
    have hmod : (((x * u1 + MOD - u0 % MOD) % MOD : ℕ) : ℤ) ≡
        ((x * u1 + MOD - u0 % MOD : ℕ) : ℤ) [ZMOD (MOD : ℤ)] := by
      rw [Int.natCast_emod]; exact Int.mod_modEq _ _
    refine hmod.trans ?_
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, Int.natCast_emod]
    have hM : ((x : ℤ) * (u1 : ℤ) + (MOD : ℤ) - (u0 : ℤ) % (MOD : ℤ)) ≡
        (x : ℤ) * (u1 : ℤ) - (u0 : ℤ) [ZMOD (MOD : ℤ)] := by
      have h1' : (MOD : ℤ) ≡ 0 [ZMOD (MOD : ℤ)] := Int.modEq_zero_iff_dvd.mpr dvd_rfl
      have h2' : (u0 : ℤ) % (MOD : ℤ) ≡ (u0 : ℤ) [ZMOD (MOD : ℤ)] := Int.mod_modEq _ _
      have h3' := ((Int.ModEq.refl ((x : ℤ) * (u1 : ℤ))).add h1').sub h2'
      simpa using h3'
    exact hM.trans ((Int.ModEq.mul_left (x : ℤ) h1).sub h0)
  · simp only [↓reduceIte, lucasY, neg_one_mul, sub_neg_eq_add]
    have hmod : (((x * u1 + u0) % MOD : ℕ) : ℤ) ≡ ((x * u1 + u0 : ℕ) : ℤ) [ZMOD (MOD : ℤ)] := by
      rw [Int.natCast_emod]; exact Int.mod_modEq _ _
    refine hmod.trans ?_
    push_cast
    exact (Int.ModEq.mul_left (x : ℤ) h1).add h0

private def lucasUModAux (x : ℕ) (yNeg : Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, u0, _ => u0 % MOD
  | j + 1, u0, u1 => lucasUModAux x yNeg j u1 (lucasStep x yNeg u0 u1)

private def lucasUMod (x : ℕ) (yNeg : Bool) (n : ℕ) : ℕ :=
  lucasUModAux x yNeg n 0 1

private theorem lucasUModAux_modEq (P : LucasSequenceParams) (x : ℕ) (yNeg : Bool)
    (hx : P.p = x) (hy : P.q = lucasY yNeg) :
    ∀ rem j (u0 u1 : ℕ),
      (u0 : ℤ) ≡ lucasU P j [ZMOD (MOD : ℤ)] →
      (u1 : ℤ) ≡ lucasU P (j + 1) [ZMOD (MOD : ℤ)] →
      (lucasUModAux x yNeg rem u0 u1 : ℤ) ≡ lucasU P (j + rem) [ZMOD (MOD : ℤ)]
  | 0, j, u0, _, h0, _ => by
    simp only [lucasUModAux, add_zero, Int.natCast_emod]
    exact (Int.mod_modEq (u0 : ℤ) (MOD : ℤ)).trans h0
  | rem + 1, j, u0, u1, h0, h1 => by
    simp only [lucasUModAux]
    have h2 := lucasStep_modEq P x yNeg hx hy u0 u1 j h0 h1
    have ih := lucasUModAux_modEq P x yNeg hx hy rem (j + 1) u1 (lucasStep x yNeg u0 u1) h1 h2
    rwa [show j + 1 + rem = j + (rem + 1) by omega] at ih

private theorem lucasUMod_modEq (P : LucasSequenceParams) (x : ℕ) (yNeg : Bool)
    (hx : P.p = x) (hy : P.q = lucasY yNeg) (n : ℕ) :
    (lucasUMod x yNeg n : ℤ) ≡ lucasU P n [ZMOD (MOD : ℤ)] := by
  have h := lucasUModAux_modEq P x yNeg hx hy n 0 0 1 (by simp [lucasU]) (by simp [lucasU])
  simpa [lucasUMod] using h

private def weightedSumModAux (x p : ℕ) (yNeg : Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc % MOD
  | rem + 1, j, u0, u1, acc =>
    let acc' := (acc + j * powMod u1 p) % MOD
    weightedSumModAux x p yNeg rem (j + 1) u1 (lucasStep x yNeg u0 u1) acc'

private def weightedSumMod (x k p : ℕ) (yNeg : Bool) : ℕ :=
  weightedSumModAux x p yNeg k 1 0 1 0

private theorem weightedSumModAux_lt (x p : ℕ) (yNeg : Bool) :
    ∀ rem j u0 u1 acc, weightedSumModAux x p yNeg rem j u0 u1 acc < MOD
  | 0, _, _, _, acc => Nat.mod_lt acc MOD_pos
  | rem + 1, _, _, _, _ => weightedSumModAux_lt x p yNeg rem _ _ _ _

private theorem weightedSumModAux_modEq (P : LucasSequenceParams) (x p : ℕ) (yNeg : Bool)
    (hx : P.p = x) (hy : P.q = lucasY yNeg) :
    ∀ rem j (u0 u1 acc : ℕ), 1 ≤ j →
      (u0 : ℤ) ≡ lucasU P (j - 1) [ZMOD (MOD : ℤ)] →
      (u1 : ℤ) ≡ lucasU P j [ZMOD (MOD : ℤ)] →
      (weightedSumModAux x p yNeg rem j u0 u1 acc : ℤ) ≡
        (acc : ℤ) + ∑ i ∈ Finset.Ico j (j + rem), (i : ℤ) * lucasU P i ^ p [ZMOD (MOD : ℤ)]
  | 0, j, _, _, acc, _, _, _ => by
    simp only [weightedSumModAux, add_zero, Finset.Ico_self, Finset.sum_empty, Int.natCast_emod]
    exact Int.mod_modEq (acc : ℤ) (MOD : ℤ)
  | rem + 1, j, u0, u1, acc, hj, h0, h1 => by
    simp only [weightedSumModAux]
    have hstep := lucasStep_modEq P x yNeg hx hy u0 u1 (j - 1) h0
      (by rwa [Nat.sub_add_cancel hj])
    have hstep' : (lucasStep x yNeg u0 u1 : ℤ) ≡ lucasU P (j + 1) [ZMOD (MOD : ℤ)] := by
      rwa [show j - 1 + 2 = j + 1 by omega] at hstep
    have ih := weightedSumModAux_modEq P x p yNeg hx hy rem (j + 1) u1
      (lucasStep x yNeg u0 u1) ((acc + j * powMod u1 p) % MOD) (by omega)
      (by simpa using h1) hstep'
    refine ih.trans ?_
    have hacc : (((acc + j * powMod u1 p) % MOD : ℕ) : ℤ) ≡
        (acc : ℤ) + (j : ℤ) * lucasU P j ^ p [ZMOD (MOD : ℤ)] := by
      rw [Int.natCast_emod]
      refine (Int.mod_modEq _ _).trans ?_
      push_cast
      exact Int.ModEq.add_left _ (Int.ModEq.mul_left _ (powMod_modEq u1 p _ h1))
    have hsum : ∑ i ∈ Finset.Ico j (j + (rem + 1)), (i : ℤ) * lucasU P i ^ p =
        (j : ℤ) * lucasU P j ^ p +
          ∑ i ∈ Finset.Ico (j + 1) (j + 1 + rem), (i : ℤ) * lucasU P i ^ p := by
      have hsplit : Finset.Ico j (j + (rem + 1)) =
          insert j (Finset.Ico (j + 1) (j + 1 + rem)) := by
        ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
    rw [hsum, ← add_assoc]
    exact hacc.add_right _

private def checkOne (x k n p q : ℕ) (yNeg : Bool) : Bool :=
  weightedSumMod x k p yNeg != powMod (lucasUMod x yNeg n) q

private theorem checkOne_eq_false_of_sol (P : LucasSequenceParams) (x k n p q : ℕ) (yNeg : Bool)
    (hx : P.p = x) (hy : P.q = lucasY yNeg)
    (hsol : ∑ j ∈ Finset.Icc 1 k, (j : ℤ) * lucasU P j ^ p = lucasU P n ^ q) :
    checkOne x k n p q yNeg = false := by
  have hL : (weightedSumMod x k p yNeg : ℤ) ≡
      ∑ j ∈ Finset.Icc 1 k, (j : ℤ) * lucasU P j ^ p [ZMOD (MOD : ℤ)] := by
    have h := weightedSumModAux_modEq P x p yNeg hx hy k 1 0 1 0 le_rfl
      (by simp [lucasU]) (by simp [lucasU])
    have hI : Finset.Ico 1 (1 + k) = Finset.Icc 1 k := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    simpa [weightedSumMod, hI] using h
  have hR : (powMod (lucasUMod x yNeg n) q : ℤ) ≡ lucasU P n ^ q [ZMOD (MOD : ℤ)] :=
    powMod_modEq _ q _ (lucasUMod_modEq P x yNeg hx hy n)
  have hLR : (weightedSumMod x k p yNeg : ℤ) ≡
      (powMod (lucasUMod x yNeg n) q : ℤ) [ZMOD (MOD : ℤ)] :=
    hL.trans (hsol ▸ hR.symm)
  have hLlt : weightedSumMod x k p yNeg < MOD := weightedSumModAux_lt x p yNeg k 1 0 1 0
  have hRlt : powMod (lucasUMod x yNeg n) q < MOD := powMod_lt _ q
  have heq : weightedSumMod x k p yNeg = powMod (lucasUMod x yNeg n) q := by
    have hmod := Int.ModEq.eq hLR
    have h1 : (weightedSumMod x k p yNeg : ℤ) % (MOD : ℤ) = (weightedSumMod x k p yNeg : ℤ) :=
      Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hLlt)
    have h2 : (powMod (lucasUMod x yNeg n) q : ℤ) % (MOD : ℤ) =
        (powMod (lucasUMod x yNeg n) q : ℤ) :=
      Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hRlt)
    rw [h1, h2] at hmod
    exact_mod_cast hmod
  simp [checkOne, heq]

private def checkDivisorsAux (N : ℕ) (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | r + 1 =>
    (if N % (r + 1) == 0 then f (r + 1) && f (N / (r + 1)) else true) &&
      checkDivisorsAux N f r

private theorem checkDivisorsAux_spec (N : ℕ) (f : ℕ → Bool) :
    ∀ R r, checkDivisorsAux N f R = true → 1 ≤ r → r ≤ R → N % r = 0 →
      f r = true ∧ f (N / r) = true
  | 0, r, _, hr1, hr0, _ => by omega
  | R + 1, r, h, hr1, hrR, hmod => by
    simp only [checkDivisorsAux, Bool.and_eq_true] at h
    by_cases heq : r = R + 1
    · subst heq
      have h1 := h.1
      simp only [hmod, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at h1
      exact h1
    · exact checkDivisorsAux_spec N f R r h.2 hr1 (by omega) hmod

private theorem checkDivisors_bound_spec (N R : ℕ) (f : ℕ → Bool)
    (h : checkDivisorsAux N f R = true) (hN : 0 < N) (hNR : N < (R + 1) * (R + 1))
    {d : ℕ} (hd : d ∣ N) : f d = true := by
  rcases hd with ⟨e, hNe⟩
  have hd1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with rfl | hpos
    · simp at hNe; omega
    · exact hpos
  have he1 : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with rfl | hpos
    · simp at hNe; omega
    · exact hpos
  by_cases hle : d ≤ R
  · exact (checkDivisorsAux_spec N f R d h hd1 hle (Nat.mod_eq_zero_of_dvd ⟨e, hNe⟩)).1
  · have he_le : e ≤ R := by
      by_contra hgt
      have h1 : R + 1 ≤ d := by omega
      have h2 : R + 1 ≤ e := by omega
      have h4 : (R + 1) * (R + 1) ≤ d * e := Nat.mul_le_mul h1 h2
      omega
    have hspec := checkDivisorsAux_spec N f R e h he1 he_le
      (Nat.mod_eq_zero_of_dvd ⟨d, by rw [Nat.mul_comm]; exact hNe⟩)
    have hdiv : N / e = d := by rw [hNe, Nat.mul_div_cancel d (by omega)]
    rw [hdiv] at hspec
    exact hspec.2

private def checkSqDivisorsAux (N : ℕ) (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | r + 1 =>
    (if N % ((r + 1) * (r + 1)) == 0 then f (r + 1) else true) &&
      checkSqDivisorsAux N f r

private theorem checkSqDivisorsAux_spec (N : ℕ) (f : ℕ → Bool) :
    ∀ R r, checkSqDivisorsAux N f R = true → 1 ≤ r → r ≤ R → N % (r * r) = 0 →
      f r = true
  | 0, r, _, hr1, hr0, _ => by omega
  | R + 1, r, h, hr1, hrR, hmod => by
    simp only [checkSqDivisorsAux, Bool.and_eq_true] at h
    by_cases heq : r = R + 1
    · subst heq
      have h1 := h.1
      simp only [hmod, beq_self_eq_true, ↓reduceIte] at h1
      exact h1
    · exact checkSqDivisorsAux_spec N f R r h.2 hr1 (by omega) hmod

private theorem checkSqDivisors_bound_spec (N R : ℕ) (f : ℕ → Bool)
    (h : checkSqDivisorsAux N f R = true) (hN : 0 < N) (hNR : N < (R + 1) * (R + 1))
    {d : ℕ} (hd : d * d ∣ N) : f d = true := by
  have hd1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with rfl | hpos
    · rcases hd with ⟨c, hc⟩; simp at hc; omega
    · exact hpos
  have hd_le : d ≤ R := by
    by_contra hgt
    have h1 : R + 1 ≤ d := by omega
    have h2 : (R + 1) * (R + 1) ≤ d * d := Nat.mul_le_mul h1 h1
    have h3 : d * d ≤ N := Nat.le_of_dvd hN hd
    omega
  exact checkSqDivisorsAux_spec N f R d h hd1 hd_le (Nat.mod_eq_zero_of_dvd hd)

private def checkRangeAux (f : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | cur, rem + 1 => f cur && checkRangeAux f (cur + 1) rem

private def checkRange (lo hi : ℕ) (f : ℕ → Bool) : Bool :=
  if lo ≤ hi then checkRangeAux f lo (hi - lo + 1) else true

private theorem checkRangeAux_spec (f : ℕ → Bool) :
    ∀ rem cur i, checkRangeAux f cur rem = true → cur ≤ i → i < cur + rem → f i = true
  | 0, cur, i, _, h1, h2 => by omega
  | rem + 1, cur, i, h, h1, h2 => by
    simp only [checkRangeAux, Bool.and_eq_true] at h
    by_cases heq : i = cur
    · subst heq; exact h.1
    · exact checkRangeAux_spec f rem (cur + 1) i h.2 (by omega) (by omega)

private theorem checkRange_spec (lo hi : ℕ) (f : ℕ → Bool) (h : checkRange lo hi f = true)
    {i : ℕ} (h1 : lo ≤ i) (h2 : i ≤ hi) : f i = true := by
  dsimp [checkRange] at h
  have hle : lo ≤ hi := le_trans h1 h2
  simp only [hle, ↓reduceIte] at h
  exact checkRangeAux_spec f (hi - lo + 1) lo i h h1 (by omega)

private def checkPair (yNeg : Bool) (p q k n : ℕ) : Bool :=
  let xMin := if yNeg then 2 else 3
  let R := (k + 1) / 2
  let S := S_val k p yNeg
  let t := rhs_val n q yNeg
  let N := (S - t).natAbs
  if 2 ≤ p && 2 ≤ q then
    checkSqDivisorsAux N (fun x =>
      if x < xMin then true
      else if mod2Ok x k n && sizeOk x k n p q then checkOne x k n p q yNeg
      else true) R
  else
    let T := if p == 1 then T_val k yNeg else 0
    let rT := if q == 1 then rT_val n yNeg else 0
    let D := T - rT
    checkDivisorsAux N (fun x =>
      if x < xMin then true
      else if (S - t + (x : ℤ) * D) % ((x : ℤ) * (x : ℤ)) == 0 &&
          mod2Ok x k n && sizeOk x k n p q then
        checkOne x k n p q yNeg
      else true) R

private theorem checkPair_ne_true_of_sol (P : LucasSequenceParams) (yNeg : Bool)
    (hy : (P.q = -1 ∧ 2 ≤ P.p) ∨ (P.q = 1 ∧ 3 ≤ P.p))
    (hy_eq : P.q = lucasY yNeg) (hxMin : (if yNeg then 2 else 3) ≤ P.p) {n k p q : ℕ}
    (hn : 0 < n) (hp : 0 < p) (hq : 0 < q) (hk : 3 ≤ k)
    (hsol : ∑ j ∈ Finset.Icc 1 k, (j : ℤ) * lucasU P j ^ p = lucasU P n ^ q) :
    checkPair yNeg p q k n ≠ true := by
  intro htrue
  set x : ℕ := P.p.toNat
  have hx_eq : P.p = (x : ℤ) := by
    have h0 : 0 ≤ P.p := by cases yNeg <;> simp at hxMin <;> omega
    exact (Int.toNat_of_nonneg h0).symm
  have hx_ge : (if yNeg then 2 else 3) ≤ x := by
    cases yNeg <;> simp only [↓reduceIte, Bool.false_eq_true] at hxMin ⊢ <;> omega
  have hy_or : P.q = 1 ∨ P.q = -1 := by
    rcases hy with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [right; left] <;> exact h1
  have hmod2 : mod2Ok x k n = true := mod2Ok_eq_true_of_sol P x k n p q hx_eq hy_or hp hq hsol
  have hsize : sizeOk x k n p q = true := sizeOk_eq_true_of_sol P hy hx_eq hn hp hq hk hsol
  have hcheck0 : checkOne x k n p q yNeg = false :=
    checkOne_eq_false_of_sol P x k n p q yNeg hx_eq hy_eq hsol
  set S := S_val k p yNeg
  set t := rhs_val n q yNeg
  set N := (S - t).natAbs
  set R := (k + 1) / 2
  have hbounds := S_val_sub_rhs_bounds (n := n) (p := p) (q := q) hk yNeg
  have hNpos : 0 < N := Int.natAbs_pos.mpr hbounds.1
  have hNR : N < (R + 1) * (R + 1) := hbounds.2
  have hdvd1 : P.p ∣ S - t := by
    have hL := sum_mod_x P yNeg hy_eq k p hp
    have hR := rhs_mod_x P yNeg hy_eq n q hq
    rw [hsol] at hL
    exact Int.modEq_iff_dvd.mp (hR.symm.trans hL)
  have hdvd1N : x ∣ N := by
    rw [hx_eq] at hdvd1
    exact Int.ofNat_dvd_left.mp hdvd1
  have hnotlt : ¬ x < (if yNeg then 2 else 3) := by omega
  dsimp [checkPair] at htrue
  by_cases h22 : 2 ≤ p ∧ 2 ≤ q
  · have hcond : (decide (2 ≤ p) && decide (2 ≤ q)) = true := by simp [h22.1, h22.2]
    simp only [hcond, ↓reduceIte] at htrue
    have hdvd2 : P.p ^ 2 ∣ S - t := by
      have hL := sum_mod_x_sq P yNeg hy_eq k p h22.1
      have hR := rhs_mod_x_sq P yNeg hy_eq n q h22.2
      rw [hsol] at hL
      exact Int.modEq_iff_dvd.mp (hR.symm.trans hL)
    have hdvd2N : x * x ∣ N := by
      have h' : ((x * x : ℕ) : ℤ) ∣ S - t := by
        rw [Nat.cast_mul, ← hx_eq, ← sq]; exact hdvd2
      exact Int.ofNat_dvd_left.mp h'
    have hres := checkSqDivisors_bound_spec N R _ htrue hNpos hNR hdvd2N
    simp only [hnotlt, hmod2, hsize, Bool.and_self, ↓reduceIte, hcheck0] at hres
    exact Bool.false_ne_true hres
  · have hcond : ¬ ((decide (2 ≤ p) && decide (2 ≤ q)) = true) := by simp [h22]
    simp only [hcond] at htrue
    set T := if p == 1 then T_val k yNeg else 0
    set rT := if q == 1 then rT_val n yNeg else 0
    have hL2 : ∑ j ∈ Finset.Icc 1 k, (j : ℤ) * lucasU P j ^ p ≡ S + P.p * T [ZMOD P.p ^ 2] := by
      by_cases hp1 : p = 1
      · subst hp1
        simpa [T, S] using sum_mod_x_sq_one P yNeg hy_eq k
      · have hbeq : (p == 1) = false := by simp [hp1]
        simpa [T, S, hbeq] using sum_mod_x_sq P yNeg hy_eq k p (by omega)
    have hR2 : lucasU P n ^ q ≡ t + P.p * rT [ZMOD P.p ^ 2] := by
      by_cases hq1 : q = 1
      · subst hq1
        simpa [rT, t] using rhs_mod_x_sq_one P yNeg hy_eq n
      · have hbeq : (q == 1) = false := by simp [hq1]
        simpa [rT, t, hbeq] using rhs_mod_x_sq P yNeg hy_eq n q (by omega)
    rw [hsol] at hL2
    have hdiff := Int.modEq_iff_dvd.mp (hR2.symm.trans hL2)
    have hdvd2 : P.p ^ 2 ∣ S - t + P.p * (T - rT) := by
      rwa [show S + P.p * T - (t + P.p * rT) = S - t + P.p * (T - rT) by ring] at hdiff
    have hres := checkDivisors_bound_spec N R _ htrue hNpos hNR hdvd1N
    have hmod0 : (S_val k p yNeg - rhs_val n q yNeg + (x : ℤ) * (T - rT)) %
        ((x : ℤ) * (x : ℤ)) = 0 := by
      rw [← hx_eq, ← sq]
      exact Int.emod_eq_zero_of_dvd hdvd2
    simp only [hnotlt, hmod0, beq_self_eq_true, hmod2, hsize, Bool.and_self, ↓reduceIte,
      hcheck0] at hres
    exact Bool.false_ne_true hres

private def checkCaseA_pq (yNeg : Bool) (p q : ℕ) : Bool :=
  checkRange 3 36 fun k =>
    let nLo := max 1 (((k - 1) * p + q - 1) / q)
    let nHi := (k * p + 6) / q + 1
    checkRange nLo nHi fun n => checkPair yNeg p q k n

private def checkCaseA_ge2 (yNeg : Bool) (p : ℕ) : Bool :=
  checkRange 2 11 fun q => checkCaseA_pq yNeg p q

private def checkCaseB_pq (yNeg : Bool) (p q : ℕ) : Bool :=
  checkRange 2 (2 * q + 8) fun n =>
    let kLo := max 35 (if 9 ≤ (n - 1) * q then ((n - 1) * q - 9) / p else 35)
    let kHi := (n * q - 1) / p + 1
    checkRange kLo kHi fun k =>
      if (k - 1) * p < n * q && (n - 1) * q < k * p + 10 then
        checkPair yNeg p q k n
      else true

private def checkCaseB_p (yNeg : Bool) (p : ℕ) : Bool :=
  checkRange (p + 1) 11 fun q => checkCaseB_pq yNeg p q

-- Case A (`q = 1`, `p = 1..11`)
private theorem caseA_q1_false_1 : checkCaseA_pq false 1 1 = true := by decide +kernel
private theorem caseA_q1_false_2 : checkCaseA_pq false 2 1 = true := by decide +kernel
private theorem caseA_q1_false_3 : checkCaseA_pq false 3 1 = true := by decide +kernel
private theorem caseA_q1_false_4 : checkCaseA_pq false 4 1 = true := by decide +kernel
private theorem caseA_q1_false_5 : checkCaseA_pq false 5 1 = true := by decide +kernel
private theorem caseA_q1_false_6 : checkCaseA_pq false 6 1 = true := by decide +kernel
private theorem caseA_q1_false_7 : checkCaseA_pq false 7 1 = true := by decide +kernel
private theorem caseA_q1_false_8 : checkCaseA_pq false 8 1 = true := by decide +kernel
private theorem caseA_q1_false_9 : checkCaseA_pq false 9 1 = true := by decide +kernel
private theorem caseA_q1_false_10 : checkCaseA_pq false 10 1 = true := by decide +kernel
private theorem caseA_q1_false_11 : checkCaseA_pq false 11 1 = true := by decide +kernel
private theorem caseA_q1_true_1 : checkCaseA_pq true 1 1 = true := by decide +kernel
private theorem caseA_q1_true_2 : checkCaseA_pq true 2 1 = true := by decide +kernel
private theorem caseA_q1_true_3 : checkCaseA_pq true 3 1 = true := by decide +kernel
private theorem caseA_q1_true_4 : checkCaseA_pq true 4 1 = true := by decide +kernel
private theorem caseA_q1_true_5 : checkCaseA_pq true 5 1 = true := by decide +kernel
private theorem caseA_q1_true_6 : checkCaseA_pq true 6 1 = true := by decide +kernel
private theorem caseA_q1_true_7 : checkCaseA_pq true 7 1 = true := by decide +kernel
private theorem caseA_q1_true_8 : checkCaseA_pq true 8 1 = true := by decide +kernel
private theorem caseA_q1_true_9 : checkCaseA_pq true 9 1 = true := by decide +kernel
private theorem caseA_q1_true_10 : checkCaseA_pq true 10 1 = true := by decide +kernel
private theorem caseA_q1_true_11 : checkCaseA_pq true 11 1 = true := by decide +kernel

-- Case A (`2 ≤ q ≤ 11`, `p = 1..11`)
private theorem caseA_ge2_false_1 : checkCaseA_ge2 false 1 = true := by decide +kernel
private theorem caseA_ge2_false_2 : checkCaseA_ge2 false 2 = true := by decide +kernel
private theorem caseA_ge2_false_3 : checkCaseA_ge2 false 3 = true := by decide +kernel
private theorem caseA_ge2_false_4 : checkCaseA_ge2 false 4 = true := by decide +kernel
private theorem caseA_ge2_false_5 : checkCaseA_ge2 false 5 = true := by decide +kernel
private theorem caseA_ge2_false_6 : checkCaseA_ge2 false 6 = true := by decide +kernel
private theorem caseA_ge2_false_7 : checkCaseA_ge2 false 7 = true := by decide +kernel
private theorem caseA_ge2_false_8 : checkCaseA_ge2 false 8 = true := by decide +kernel
private theorem caseA_ge2_false_9 : checkCaseA_ge2 false 9 = true := by decide +kernel
private theorem caseA_ge2_false_10 : checkCaseA_ge2 false 10 = true := by decide +kernel
private theorem caseA_ge2_false_11 : checkCaseA_ge2 false 11 = true := by decide +kernel
private theorem caseA_ge2_true_1 : checkCaseA_ge2 true 1 = true := by decide +kernel
private theorem caseA_ge2_true_2 : checkCaseA_ge2 true 2 = true := by decide +kernel
private theorem caseA_ge2_true_3 : checkCaseA_ge2 true 3 = true := by decide +kernel
private theorem caseA_ge2_true_4 : checkCaseA_ge2 true 4 = true := by decide +kernel
private theorem caseA_ge2_true_5 : checkCaseA_ge2 true 5 = true := by decide +kernel
private theorem caseA_ge2_true_6 : checkCaseA_ge2 true 6 = true := by decide +kernel
private theorem caseA_ge2_true_7 : checkCaseA_ge2 true 7 = true := by decide +kernel
private theorem caseA_ge2_true_8 : checkCaseA_ge2 true 8 = true := by decide +kernel
private theorem caseA_ge2_true_9 : checkCaseA_ge2 true 9 = true := by decide +kernel
private theorem caseA_ge2_true_10 : checkCaseA_ge2 true 10 = true := by decide +kernel
private theorem caseA_ge2_true_11 : checkCaseA_ge2 true 11 = true := by decide +kernel

-- Case B (`p < q ≤ 11`, `p = 1..10`)
private theorem caseB_false_1 : checkCaseB_p false 1 = true := by decide +kernel
private theorem caseB_false_2 : checkCaseB_p false 2 = true := by decide +kernel
private theorem caseB_false_3 : checkCaseB_p false 3 = true := by decide +kernel
private theorem caseB_false_4 : checkCaseB_p false 4 = true := by decide +kernel
private theorem caseB_false_5 : checkCaseB_p false 5 = true := by decide +kernel
private theorem caseB_false_6 : checkCaseB_p false 6 = true := by decide +kernel
private theorem caseB_false_7 : checkCaseB_p false 7 = true := by decide +kernel
private theorem caseB_false_8 : checkCaseB_p false 8 = true := by decide +kernel
private theorem caseB_false_9 : checkCaseB_p false 9 = true := by decide +kernel
private theorem caseB_false_10 : checkCaseB_p false 10 = true := by decide +kernel
private theorem caseB_true_1 : checkCaseB_p true 1 = true := by decide +kernel
private theorem caseB_true_2 : checkCaseB_p true 2 = true := by decide +kernel
private theorem caseB_true_3 : checkCaseB_p true 3 = true := by decide +kernel
private theorem caseB_true_4 : checkCaseB_p true 4 = true := by decide +kernel
private theorem caseB_true_5 : checkCaseB_p true 5 = true := by decide +kernel
private theorem caseB_true_6 : checkCaseB_p true 6 = true := by decide +kernel
private theorem caseB_true_7 : checkCaseB_p true 7 = true := by decide +kernel
private theorem caseB_true_8 : checkCaseB_p true 8 = true := by decide +kernel
private theorem caseB_true_9 : checkCaseB_p true 9 = true := by decide +kernel
private theorem caseB_true_10 : checkCaseB_p true 10 = true := by decide +kernel

private theorem checkCaseA_all (yNeg : Bool) {p q : ℕ}
    (hp : 0 < p) (hp11 : p ≤ 11) (hq : 0 < q) (hq11 : q ≤ 11) :
    checkCaseA_pq yNeg p q = true := by
  by_cases hq1 : q = 1
  · subst hq1
    match yNeg, p with
    | false, 1 => exact caseA_q1_false_1
    | false, 2 => exact caseA_q1_false_2
    | false, 3 => exact caseA_q1_false_3
    | false, 4 => exact caseA_q1_false_4
    | false, 5 => exact caseA_q1_false_5
    | false, 6 => exact caseA_q1_false_6
    | false, 7 => exact caseA_q1_false_7
    | false, 8 => exact caseA_q1_false_8
    | false, 9 => exact caseA_q1_false_9
    | false, 10 => exact caseA_q1_false_10
    | false, 11 => exact caseA_q1_false_11
    | true, 1 => exact caseA_q1_true_1
    | true, 2 => exact caseA_q1_true_2
    | true, 3 => exact caseA_q1_true_3
    | true, 4 => exact caseA_q1_true_4
    | true, 5 => exact caseA_q1_true_5
    | true, 6 => exact caseA_q1_true_6
    | true, 7 => exact caseA_q1_true_7
    | true, 8 => exact caseA_q1_true_8
    | true, 9 => exact caseA_q1_true_9
    | true, 10 => exact caseA_q1_true_10
    | true, 11 => exact caseA_q1_true_11
    | _, 0 | _, _ + 12 => omega
  · have hge : checkCaseA_ge2 yNeg p = true := by
      match yNeg, p with
      | false, 1 => exact caseA_ge2_false_1
      | false, 2 => exact caseA_ge2_false_2
      | false, 3 => exact caseA_ge2_false_3
      | false, 4 => exact caseA_ge2_false_4
      | false, 5 => exact caseA_ge2_false_5
      | false, 6 => exact caseA_ge2_false_6
      | false, 7 => exact caseA_ge2_false_7
      | false, 8 => exact caseA_ge2_false_8
      | false, 9 => exact caseA_ge2_false_9
      | false, 10 => exact caseA_ge2_false_10
      | false, 11 => exact caseA_ge2_false_11
      | true, 1 => exact caseA_ge2_true_1
      | true, 2 => exact caseA_ge2_true_2
      | true, 3 => exact caseA_ge2_true_3
      | true, 4 => exact caseA_ge2_true_4
      | true, 5 => exact caseA_ge2_true_5
      | true, 6 => exact caseA_ge2_true_6
      | true, 7 => exact caseA_ge2_true_7
      | true, 8 => exact caseA_ge2_true_8
      | true, 9 => exact caseA_ge2_true_9
      | true, 10 => exact caseA_ge2_true_10
      | true, 11 => exact caseA_ge2_true_11
      | _, 0 | _, _ + 12 => omega
    exact checkRange_spec 2 11 _ hge (by omega) hq11

private theorem checkCaseB_all (yNeg : Bool) {p q : ℕ}
    (hp : 0 < p) (hpq : p < q) (hq11 : q ≤ 11) :
    checkCaseB_pq yNeg p q = true := by
  have hB : checkCaseB_p yNeg p = true := by
    match yNeg, p with
    | false, 1 => exact caseB_false_1
    | false, 2 => exact caseB_false_2
    | false, 3 => exact caseB_false_3
    | false, 4 => exact caseB_false_4
    | false, 5 => exact caseB_false_5
    | false, 6 => exact caseB_false_6
    | false, 7 => exact caseB_false_7
    | false, 8 => exact caseB_false_8
    | false, 9 => exact caseB_false_9
    | false, 10 => exact caseB_false_10
    | true, 1 => exact caseB_true_1
    | true, 2 => exact caseB_true_2
    | true, 3 => exact caseB_true_3
    | true, 4 => exact caseB_true_4
    | true, 5 => exact caseB_true_5
    | true, 6 => exact caseB_true_6
    | true, 7 => exact caseB_true_7
    | true, 8 => exact caseB_true_8
    | true, 9 => exact caseB_true_9
    | true, 10 => exact caseB_true_10
    | _, 0 | _, _ + 11 => omega
  exact checkRange_spec (p + 1) 11 _ hB (by omega) hq11

/-- **No solutions of $\sum_{j=1}^k j U_j^p = U_n^q$ when $y = -1$ and $x \ge 2$ or $y = 1$ and
$x \ge 3$, with $k \ge 3$ and exponents at most $11$.** Let $y \in \{1, -1\}$, let $x$ be an
integer with $x \ge 2$ if $y = -1$ and $x \ge 3$ if $y = 1$, and let $(U_m)$ be the Lucas sequence
with parameters $(x, y)$, given by $U_0 = 0$, $U_1 = 1$ and $U_{m+2} = x U_{m+1} - y U_m$. If $n$,
$p$, $q$ are positive integers with $p \le 11$ and $q \le 11$, and $k \ge 3$ is an integer, then
$\sum_{j=1}^k j U_j^p \ne U_n^q$.

Source: Benjamin Earp-Lynch, Simon Earp-Lynch, Omar Kihel and Puntani Pongsumpun, *Extension of the
Equation ∑ j F_j^p = F_n^q to a Family of Lucas Sequences*, The Fibonacci Quarterly 62 (2024),
no. 3, Theorem 1.1 (`fq-2024-earplynch07182024-thm-1.1`), second part. -/
public theorem weighted_power_sum_ne_lucasU_pow (P : LucasSequenceParams)
    (hy : (P.q = -1 ∧ 2 ≤ P.p) ∨ (P.q = 1 ∧ 3 ≤ P.p)) {n k p q : ℕ} (hn : 0 < n)
    (hp : 0 < p) (hq : 0 < q) (hp11 : p ≤ 11) (hq11 : q ≤ 11) (hk : 3 ≤ k) :
    ∑ j ∈ Finset.Icc 1 k, (j : ℤ) * lucasU P j ^ p ≠ lucasU P n ^ q := by
  intro hsol
  set yNeg : Bool := decide (P.q = -1)
  have hy_eq : P.q = lucasY yNeg := by
    rcases hy with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [yNeg, lucasY, h1]
  have hxMin : (if yNeg then 2 else 3) ≤ P.p := by
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [yNeg, h1, h2]
  have hfail := checkPair_ne_true_of_sol P yNeg hy hy_eq hxMin hn hp hq hk hsol
  rcases norm_bound_reduction P hy hn hp hq hp11 hq11 hk hsol with
    ⟨hk36, hlo, hhi⟩ | ⟨hpq, hk35, hnB, hlo, hhi⟩
  · have hA := checkCaseA_all yNeg hp hp11 hq hq11
    have hAk := checkRange_spec 3 36 _ hA hk hk36
    have hnLo : max 1 (((k - 1) * p + q - 1) / q) ≤ n := by
      refine max_le hn ?_
      have h1 : (k - 1) * p + q - 1 < (n + 1) * q := by rw [Nat.add_mul, one_mul]; omega
      have h2 : ((k - 1) * p + q - 1) / q < n + 1 := (Nat.div_lt_iff_lt_mul hq).mpr h1
      omega
    have hnHi : n ≤ (k * p + 6) / q + 1 := by
      have h1 : (n - 1) * q ≤ k * p + 6 := by omega
      have h2 : n - 1 ≤ (k * p + 6) / q := (Nat.le_div_iff_mul_le hq).mpr h1
      omega
    exact hfail (checkRange_spec _ _ _ hAk hnLo hnHi)
  · have hB := checkCaseB_all yNeg hp hpq hq11
    have hn2 : 2 ≤ n := by
      by_contra! hle
      have hn1 : n = 1 := by omega
      have hlow := (weighted_sum_bounds P hy hk hp).1
      rw [hsol, hn1, lucasU, one_pow] at hlow
      have hUk : 1 ≤ lucasU P k := (lucasU_step_ge_two_mul P hy k (by omega)).2
      have hUkp : 1 ≤ lucasU P k ^ p := one_le_pow₀ hUk
      nlinarith only [hlow, hUkp, hk]
    have hBn := checkRange_spec 2 (2 * q + 8) _ hB hn2 hnB
    have hkLo : max 35 (if 9 ≤ (n - 1) * q then ((n - 1) * q - 9) / p else 35) ≤ k := by
      refine max_le hk35 ?_
      split_ifs with h9
      · exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm p k]; omega)
      · exact hk35
    have hkHi : k ≤ (n * q - 1) / p + 1 := by
      have h1 : (k - 1) * p ≤ n * q - 1 := by omega
      have h2 : k - 1 ≤ (n * q - 1) / p := (Nat.le_div_iff_mul_le hp).mpr h1
      omega
    have hBk := checkRange_spec _ _ _ hBn hkLo hkHi
    simp only [hlo, hhi, decide_true, Bool.and_self, ↓reduceIte] at hBk
    exact hfail hBk

end

end MetaMathlibExt
