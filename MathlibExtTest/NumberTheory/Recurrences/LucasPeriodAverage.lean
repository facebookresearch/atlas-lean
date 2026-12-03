/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverage

/-! # Tests for periods and sums of second-order recurrences -/

namespace MetaMathlibExt.secondOrder_sum_dvd_of_period_dvd

-- The Fibonacci pair returns modulo 4 after six steps. The initial values of w are arbitrary.
example (w : ℕ → ℤ) (hw : ∀ k, w (k + 2) = w (k + 1) + w k) (m : ℕ) :
    (4 : ℤ) ∣ ∑ i ∈ Finset.Icc 1 (6 * m), w i := by
  have h₆ : lucasUPeriod fibonacciLucasParams 4 ∣ 6 :=
    Function.isPeriodicPt_iff_minimalPeriod_dvd.mp (by decide)
  have hcop : IsCoprime (4 : ℤ) (-1) := ⟨0, -1, by decide⟩
  apply (secondOrder_sum_dvd_of_period_dvd fibonacciLucasParams (by decide) 4 (by decide)
    (by simpa [fibonacciLucasParams] using hcop)).2 _ (dvd_mul_of_dvd_left h₆ m)
  simpa [fibonacciLucasParams] using hw

-- Modulo 2 the pair for (P, Q) = (0, 1) returns after two steps and the sum is odd.
-- Here the modulus shares a factor with P - Q - 1.
example : lucasUPeriod ⟨0, 1, by decide⟩ 2 ∣ 2 ∧
    ¬ (2 : ℤ) ∣ ∑ i ∈ Finset.Icc 1 2, lucasU ⟨0, 1, by decide⟩ i :=
  ⟨Function.isPeriodicPt_iff_minimalPeriod_dvd.mp (by decide), by decide⟩

end MetaMathlibExt.secondOrder_sum_dvd_of_period_dvd

namespace MetaMathlibExt.lucasUPeriod_isPeriod_of_secondOrder

-- Modulo 3 the first positive Fibonacci zero is at 4 and the next residue is 2.
-- The restricted shift therefore scales every solution of the Fibonacci recurrence by 2.
example (w : ℕ → ℤ) (hw : ∀ k, w (k + 2) = w (k + 1) + w k) (n : ℕ) :
    w (n + 4) ≡ 2 * w n [ZMOD 3] := by
  have hρ : lucasURestrictedPeriod fibonacciLucasParams 3 = 4 := by
    apply IsLeast.csInf_eq
    constructor
    · exact ⟨by decide, by decide, 2, -3, by decide⟩
    · rintro k ⟨hk, hdvd, -⟩
      by_contra! h
      have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl <;> revert hdvd <;> decide
  have hcop : IsCoprime (3 : ℤ) (-1) := ⟨0, -1, by decide⟩
  have h := (lucasUPeriod_isPeriod_of_secondOrder fibonacciLucasParams 3 (by decide) hcop w
    (by simpa [fibonacciLucasParams] using hw)).2.2.2 n
  rw [hρ] at h
  exact h.trans ((by decide : lucasU fibonacciLucasParams (4 + 1) ≡ 2 [ZMOD 3]).mul_right _)

end MetaMathlibExt.lucasUPeriod_isPeriod_of_secondOrder

namespace MetaMathlibExt.SecondOrderSumFormulaTests

-- A realizable recurrence for every initial pair; only the recurrence is supplied here.
private def terms (params : LucasSequenceParams) (a b : ℤ) : ℕ → ℤ
  | 0 => a
  | 1 => b
  | k + 2 => params.p * terms params a b (k + 1) - params.q * terms params a b k

private theorem terms_rec (params : LucasSequenceParams) (a b : ℤ) (k : ℕ) :
    terms params a b (k + 2) =
      params.p * terms params a b (k + 1) - params.q * terms params a b k := rfl

private def ordinary : LucasSequenceParams := ⟨4, 1, by decide⟩
private def signed : LucasSequenceParams := ⟨-6, -7, by decide⟩

-- Nonzero coefficient 2: arbitrary initial values and an unrestricted sum endpoint.
example (a b : ℤ) (n : ℕ) :
    2 * ∑ i ∈ Finset.Icc 1 n, terms ordinary a b i =
      terms ordinary a b (n + 1) - b - (terms ordinary a b n - a) := by
  simpa only [ordinary, terms, one_mul, Int.reduceSub, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat] using
    ((secondOrder_sum_formula ordinary (by decide) _ (terms_rec ordinary a b)).1
      (by decide)).1 n

-- Keep the empty and singleton intervals explicit, with neither initial value fixed.
example (a b : ℤ) :
    2 * ∑ i ∈ Finset.Icc 1 0, terms ordinary a b i = b - b - (a - a) ∧
    2 * ∑ i ∈ Finset.Icc 1 1, terms ordinary a b i =
      terms ordinary a b 2 - b - (b - a) := by
  have h := ((secondOrder_sum_formula ordinary (by decide) _
    (terms_rec ordinary a b)).1 (by decide)).1
  constructor
  · simpa only [ordinary, terms, one_mul, Int.reduceSub, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat] using h 0
  · simpa only [ordinary, terms, one_mul, Int.reduceSub, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat] using h 1

-- Zero coefficient P-Q-1, negative Q, and the natural-to-integer cast of n.
example (a b : ℤ) (n : ℕ) :
    (-8) * ∑ i ∈ Finset.Icc 1 n, terms signed a b i =
      (b - a) * lucasU signed (n + 1) - (n : ℤ) * (b + 7 * a) + a - b := by
  simpa only [signed, terms, neg_mul, sub_neg_eq_add, Int.reduceSub] using
    (secondOrder_sum_formula signed (by decide) _ (terms_rec signed a b)).2
      (by decide) n

example (a b : ℤ) :
    (-8) * ∑ i ∈ Finset.Icc 1 0, terms signed a b i = (b - a) + a - b ∧
    (-8) * ∑ i ∈ Finset.Icc 1 1, terms signed a b i =
      (b - a) * (-6) - (b + 7 * a) + a - b := by
  have h := (secondOrder_sum_formula signed (by decide) _
    (terms_rec signed a b)).2 (by decide)
  constructor
  · simpa only [signed, terms, lucasU, one_mul, mul_one, mul_zero, zero_mul,
      sub_zero, neg_mul, sub_neg_eq_add, Int.reduceSub, Nat.cast_zero, Nat.cast_one] using h 0
  · simpa only [signed, terms, lucasU, one_mul, mul_one, mul_zero, zero_mul,
      sub_zero, neg_mul, sub_neg_eq_add, Int.reduceSub, Nat.cast_zero, Nat.cast_one] using h 1

private theorem two_steps : lucasUPeriod ordinary 2 ∣ 2 :=
  Function.isPeriodicPt_iff_minimalPeriod_dvd.mp (by decide)

-- Only coprimality with Q is supplied, not with the coefficient 2.
-- This includes zero and arbitrarily large positive multiples of a returning shift.
example (a b : ℤ) (m : ℕ) :
    (2 : ℤ) ∣ terms ordinary a b (2 * m + 1) - b -
      (terms ordinary a b (2 * m) - a) := by
  have hcop : IsCoprime (2 : ℤ) ordinary.q := ⟨0, 1, by decide⟩
  simpa only [ordinary, terms, one_mul, Int.reduceSub, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat] using
    ((secondOrder_sum_formula ordinary (by decide) _ (terms_rec ordinary a b)).1
      (by decide)).2 2 (2 * m) (by decide) hcop (dvd_mul_of_dvd_left two_steps m)

-- r=0 is permitted for every positive modulus coprime to Q.
example (a b : ℤ) (n : ℕ) (hn : 0 < n) (hq : IsCoprime (n : ℤ) ordinary.q) :
    (n : ℤ) ∣ terms ordinary a b 1 - b - (terms ordinary a b 0 - a) := by
  simpa only [ordinary, terms, one_mul, Int.reduceSub, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat] using
    ((secondOrder_sum_formula ordinary (by decide) _ (terms_rec ordinary a b)).1
      (by decide)).2 n 0 hn hq (dvd_zero _)

-- Modulus 1 must use the public theorem without imposing a nontrivial-ring assumption.
example (a b : ℤ) (r : ℕ) :
    (1 : ℤ) ∣ terms ordinary a b (r + 1) - b - (terms ordinary a b r - a) := by
  have hper : lucasUPeriod ordinary 1 = 1 :=
    Function.minimalPeriod_eq_one_iff_isFixedPt.mpr (Subsingleton.elim _ _)
  have hr : lucasUPeriod ordinary 1 ∣ r := by rw [hper]; exact one_dvd r
  have hcop : IsCoprime (1 : ℤ) ordinary.q := ⟨1, 0, by decide⟩
  simpa only [ordinary, terms, one_mul, Int.reduceSub, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat] using
    ((secondOrder_sum_formula ordinary (by decide) _ (terms_rec ordinary a b)).1
      (by decide)).2 1 r (by decide) hcop hr

-- The numerator is divisible, but cancelling the shared coefficient is invalid.
example : (2 : ℤ) ∣ lucasU ordinary 3 - 1 - lucasU ordinary 2 ∧
    ¬ (2 : ℤ) ∣ ∑ i ∈ Finset.Icc 1 2, lucasU ordinary i := by
  constructor
  · have hcop : IsCoprime (2 : ℤ) ordinary.q := ⟨0, 1, by decide⟩
    simpa only [ordinary, lucasU, one_mul, sub_zero, Nat.cast_ofNat] using
      ((secondOrder_sum_formula ordinary (by decide) _ (lucasU_add_two ordinary)).1
        (by decide)).2 2 2 (by decide) hcop two_steps
  · decide

-- The valid special identity evaluates to 40, which is not divisible by 3.
-- The omitted congruence is deliberately not asserted.
example : lucasUPeriod signed 3 = 2 ∧ IsCoprime (3 : ℤ) signed.q ∧
    (-8) * ∑ i ∈ Finset.Icc 1 2, lucasU signed i = lucasU signed 3 - 1 - 2 ∧
    lucasU signed 3 - 1 - 2 = 40 ∧ ¬ (3 : ℤ) ∣ lucasU signed 3 - 1 - 2 := by
  have hper : lucasUPeriod signed 3 = 2 := by
    have : Fact (Nat.Prime 2) := ⟨by decide⟩
    apply Function.minimalPeriod_eq_prime
    · decide
    · decide
  refine ⟨hper, ⟨-2, -1, by decide⟩, ?_, by decide, by decide⟩
  simpa [signed, lucasU] using
    (secondOrder_sum_formula signed (by decide) _ (lucasU_add_two signed)).2
      (by decide) 2

end MetaMathlibExt.SecondOrderSumFormulaTests

namespace MathlibExtTest.LucasIntegralAveragesLcm

open MetaMathlibExt

private abbrev params : LucasSequenceParams := ⟨1, 2, by decide⟩

-- U₁, U₂, U₃ are 1, 1, -1. Both length-two sums are divisible by 2.
private theorem two_sums : (∑ i ∈ Finset.Icc 1 2, lucasU params i) = 2 ∧
    (∑ i ∈ Finset.Icc 1 2, lucasU params (i + 1)) = 0 := by
  have hI : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  have h₂ : lucasU params 2 = 1 := by
    rw [show (2 : ℕ) = 0 + 2 by decide, lucasU_add_two, lucasU_zero, lucasU_one]
    decide
  have h₃ : lucasU params 3 = -1 := by
    rw [show (3 : ℕ) = 1 + 2 by decide, lucasU_add_two, h₂, lucasU_one]
    decide
  rw [hI, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  simp only [Nat.reduceAdd, lucasU_one, h₂, h₃]
  decide

-- Here 2 is not coprime to Q, but every recurrence still repeats modulo 2 from index 1.
example : lucasAllAveragesIntegral params 2 := by
  have havg : lucasAllAveragesIntegral params 2 := by
    apply (lucasAllAveragesIntegral_iff_dvd_lucas_sums params 2).mpr
    rw [two_sums.1, two_sums.2]
    exact ⟨dvd_rfl, dvd_zero _⟩
  have hm : 1 ∈ lucasAverageSet params :=
    (mem_lucasAverageSet_iff_return_and_dvd_sum params 1).mpr
      ⟨by decide, ⟨1, 0, by decide⟩, one_dvd _, one_dvd _, one_dvd _⟩
  have hper (w : ℕ → ℤ)
      (hw : ∀ k, w (k + 2) = params.p * w (k + 1) - params.q * w k)
      (k : ℕ) (hk : 1 ≤ k) : w (k + 2) ≡ w k [ZMOD 2] := by
    have hstep (j : ℕ) : w (j + 2) ≡ w (j + 1) [ZMOD 2] := by
      apply Int.modEq_iff_dvd.mpr
      refine ⟨w j, ?_⟩
      rw [hw j]
      simp
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    exact (hstep (j + 1)).trans (hstep j)
  simpa only [show Nat.lcm 1 2 = 2 by decide] using
    lucasAllAveragesIntegral_lcm params 1 2 (by decide) hper havg hm

-- With (P, Q) = (2, 1), the arithmetic recurrence wᵢ = i has positive, non-coprime
-- lengths 9 and 15 with integral averages. The longer block has length 45 and sum 1035.
example : Nat.lcm 9 15 = 45 ∧ (∑ i ∈ Finset.Icc 1 (Nat.lcm 9 15), (i : ℤ)) = 1035 ∧
    ((Nat.lcm 9 15 : ℕ) : ℤ) ∣ 1035 := by decide

end MathlibExtTest.LucasIntegralAveragesLcm
