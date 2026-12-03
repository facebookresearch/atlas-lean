/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.Recurrences.DegenerateSecondOrder
import MathlibExt.NumberTheory.Recurrences.LucasBinetFormula
import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverage
import Mathlib.Tactic.Ring

/-! # Tests for periods and sums of second-order recurrences -/

namespace MathlibExtTest.LucasPeriodAverage

open MetaMathlibExt

private abbrev alternatingParams : LucasSequenceParams := ⟨0, 1, by decide⟩

-- Recover the parameters from F₀, F₁, F₂, F₃ without unfolding the parameter bundle.
private theorem fibonacciParams_values :
    fibonacciLucasParams.p = 1 ∧ fibonacciLucasParams.q = -1 := by
  have h₀ := lucasU_add_two fibonacciLucasParams 0
  have h₁ := lucasU_add_two fibonacciLucasParams 1
  have hf₂ : Nat.fib 2 = 1 := by decide
  have hf₃ : Nat.fib 3 = 2 := by decide
  simp only [Nat.reduceAdd, lucasU_fibonacciLucasParams, Nat.fib_zero, Nat.fib_one, hf₂, hf₃,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_one, mul_zero, sub_zero] at h₀ h₁
  exact ⟨h₀.symm, by omega⟩

private theorem lucasU_two_eq (params : LucasSequenceParams) : lucasU params 2 = params.p := by
  simpa only [Nat.reduceAdd, lucasU_one, lucasU_zero, mul_one, mul_zero, sub_zero] using
    lucasU_add_two params 0

private theorem lucasU_three_eq (params : LucasSequenceParams) :
    lucasU params 3 = params.p * params.p - params.q := by
  simpa only [Nat.reduceAdd, lucasU_two_eq, lucasU_one, mul_one] using lucasU_add_two params 1

-- The Fibonacci pair returns modulo 4 after six steps. The initial values of w are arbitrary.
example (w : ℕ → ℤ) (hw : ∀ k, w (k + 2) = w (k + 1) + w k) (m : ℕ) :
    (4 : ℤ) ∣ ∑ i ∈ Finset.Icc 1 (6 * m), w i := by
  have h₆ : lucasUPeriod fibonacciLucasParams 4 ∣ 6 := by
    rw [lucasUPeriod_dvd_iff, lucasU_fibonacciLucasParams, lucasU_fibonacciLucasParams]
    decide
  have hcop : IsCoprime (4 : ℤ) (-1) := ⟨0, -1, by decide⟩
  apply (secondOrder_sum_dvd_of_period_dvd fibonacciLucasParams
    (by norm_num [fibonacciParams_values.1, fibonacciParams_values.2]) 4 (by decide)
    (by simpa [fibonacciParams_values.1, fibonacciParams_values.2] using hcop)).2 _
    (dvd_mul_of_dvd_left h₆ m)
  simpa [fibonacciParams_values.1, fibonacciParams_values.2, sub_neg_eq_add] using hw

-- Modulo 2 the pair for (P, Q) = (0, 1) returns after two steps and the sum is odd.
-- Here the modulus shares a factor with P - Q - 1.
example : lucasUPeriod alternatingParams 2 ∣ 2 ∧
    ¬ (2 : ℤ) ∣ ∑ i ∈ Finset.Icc 1 2, lucasU alternatingParams i := by
  have h12 : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  constructor
  · rw [lucasUPeriod_dvd_iff, lucasU_two_eq, lucasU_three_eq]
    decide
  · rw [h12, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), lucasU_one, lucasU_two_eq]
    decide

-- Modulo 3 the first positive Fibonacci zero is at 4 and the next residue is 2.
-- The restricted shift therefore scales every solution of the Fibonacci recurrence by 2.
example (w : ℕ → ℤ) (hw : ∀ k, w (k + 2) = w (k + 1) + w k) (n : ℕ) :
    w (n + 4) ≡ 2 * w n [ZMOD 3] := by
  have hcop : IsCoprime (3 : ℤ) fibonacciLucasParams.q := by
    rw [fibonacciParams_values.2]
    exact ⟨0, -1, by decide⟩
  have hρ : lucasURestrictedPeriod fibonacciLucasParams 3 = 4 := by
    have hub : lucasURestrictedPeriod fibonacciLucasParams 3 ≤ 4 := by
      apply lucasURestrictedPeriod_le_of_return fibonacciLucasParams 3 4 (by decide)
      · rw [lucasU_fibonacciLucasParams]
        decide
      · rw [lucasU_fibonacciLucasParams]
        exact ⟨-1, 2, by decide⟩
    obtain ⟨-, hpos, -, hshift⟩ := lucasUPeriod_isPeriod_of_secondOrder fibonacciLucasParams 3
      (by decide) hcop _ (lucasU_add_two fibonacciLucasParams)
    have hdvd : (3 : ℤ) ∣ (Nat.fib (lucasURestrictedPeriod fibonacciLucasParams 3) : ℤ) := by
      simpa only [Nat.zero_add, lucasU_zero, mul_zero, Int.modEq_zero_iff_dvd, Nat.cast_ofNat,
        lucasU_fibonacciLucasParams] using hshift 0
    by_contra hne
    have hs : lucasURestrictedPeriod fibonacciLucasParams 3 = 1 ∨
        lucasURestrictedPeriod fibonacciLucasParams 3 = 2 ∨
        lucasURestrictedPeriod fibonacciLucasParams 3 = 3 := by omega
    rcases hs with h | h | h <;> rw [h] at hdvd <;> revert hdvd <;> decide
  have h := (lucasUPeriod_isPeriod_of_secondOrder fibonacciLucasParams 3 (by decide) hcop
    w (by simpa [fibonacciParams_values.1, fibonacciParams_values.2, sub_neg_eq_add]
      using hw)).2.2.2 n
  rw [hρ, lucasU_fibonacciLucasParams] at h
  exact h.trans ((by decide : ((Nat.fib (4 + 1) : ℕ) : ℤ) ≡ 2 [ZMOD 3]).mul_right _)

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
  · simpa only [Nat.reduceAdd, lucasU_one, signed, terms, one_mul, mul_one, mul_zero,
      zero_mul, sub_zero, neg_mul, sub_neg_eq_add, Int.reduceSub, Nat.cast_zero] using h 0
  · simpa only [Nat.reduceAdd, lucasU_two_eq, signed, terms, one_mul, mul_one, mul_zero,
      zero_mul, sub_zero, neg_mul, sub_neg_eq_add, Int.reduceSub, Nat.cast_one] using h 1

private theorem two_steps : lucasUPeriod ordinary 2 ∣ 2 := by
  rw [lucasUPeriod_dvd_iff, lucasU_two_eq, lucasU_three_eq]
  decide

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
  have hper : lucasUPeriod ordinary 1 = 1 := by
    apply Nat.dvd_one.mp
    exact (lucasUPeriod_dvd_iff ordinary 1 1).2 ⟨one_dvd _, one_dvd _⟩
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
    simpa only [ordinary, lucasU_zero, lucasU_one, one_mul, sub_zero, Nat.cast_ofNat] using
      ((secondOrder_sum_formula ordinary (by decide) _ (lucasU_add_two ordinary)).1
        (by decide)).2 2 2 (by decide) hcop two_steps
  · have h12 : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
    rw [h12, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), lucasU_one, lucasU_two_eq]
    decide

-- The valid special identity evaluates to 40, which is not divisible by 3.
-- The omitted congruence is deliberately not asserted.
example : lucasUPeriod signed 3 = 2 ∧ IsCoprime (3 : ℤ) signed.q ∧
    (-8) * ∑ i ∈ Finset.Icc 1 2, lucasU signed i = lucasU signed 3 - 1 - 2 ∧
    lucasU signed 3 - 1 - 2 = 40 ∧ ¬ (3 : ℤ) ∣ lucasU signed 3 - 1 - 2 := by
  have htwo : lucasUPeriod signed 3 ∣ 2 := by
    rw [lucasUPeriod_dvd_iff, lucasU_two_eq, lucasU_three_eq]
    decide
  have hone : ¬ lucasUPeriod signed 3 ∣ 1 := by
    rw [lucasUPeriod_dvd_iff, lucasU_one]
    simp
  have hper : lucasUPeriod signed 3 = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp htwo with h | h
    · exact False.elim (hone (h ▸ dvd_rfl))
    · exact h
  have hvalue : lucasU signed 3 - 1 - 2 = 40 := by
    rw [lucasU_three_eq]
    decide
  refine ⟨hper, ⟨-2, -1, by decide⟩, ?_, hvalue, ?_⟩
  · have h := (secondOrder_sum_formula signed (by decide) _ (lucasU_add_two signed)).2
      (by decide) 2
    simpa only [signed, lucasU_zero, lucasU_one, Int.reduceSub, Nat.reduceAdd, Nat.cast_ofNat,
      neg_mul, mul_zero, mul_one, one_mul, sub_zero, add_zero, sub_right_comm] using h
  · rw [hvalue]
    decide

private abbrev nonzeroParams : LucasSequenceParams := ⟨5, 6, by decide⟩
private abbrev zeroParams : LucasSequenceParams := ⟨3, 2, by decide⟩
private abbrev repeatedParams : LucasSequenceParams := ⟨2, 1, by decide⟩

private theorem firstThree : Finset.Icc (1 : ℕ) 3 = {1, 2, 3} := by decide

-- For roots 3 and 2 the first four terms are 1, 5, 19, 65. Both sides are -50.
example :
    (-2 : ℤ) * ∑ i ∈ Finset.Icc 1 3, lucasU nonzeroParams i = -50 ∧
    lucasU nonzeroParams 4 - 1 - 6 * lucasU nonzeroParams 3 = -50 := by
  have h (n : ℕ) : lucasU nonzeroParams n = 3 ^ n - 2 ^ n := by
    have hb := (lucas_binet_formulas_of_field nonzeroParams (3 : ℚ) 2
      (by norm_num [nonzeroParams]) (by norm_num [nonzeroParams])).1 (by decide) n |>.1
    norm_num at hb
    exact_mod_cast hb
  constructor <;> norm_num [firstThree, Finset.sum_insert, h]

-- For roots 2 and 1 the first four terms are 1, 3, 7, 15. Both sides are 11.
example :
    (2 - 1 : ℤ) * ∑ i ∈ Finset.Icc 1 3, lucasU zeroParams i = 11 ∧
    lucasU zeroParams 4 - 1 - 3 = 11 := by
  have h (n : ℕ) : lucasU zeroParams n = 2 ^ n - 1 := by
    have hb := (lucas_binet_formulas_of_field zeroParams (2 : ℚ) 1
      (by norm_num [zeroParams]) (by norm_num [zeroParams])).1 (by decide) n |>.1
    norm_num at hb
    exact_mod_cast hb
  constructor <;> norm_num [firstThree, Finset.sum_insert, h]

-- With a repeated root at 1, the terms are the indices and both sides are zero.
example :
    (1 - 1 : ℤ) * ∑ i ∈ Finset.Icc 1 3, lucasU repeatedParams i = 0 ∧
    lucasU repeatedParams 4 - 1 - 3 = 0 := by
  have h (n : ℕ) : lucasU repeatedParams n = n := by
    have hb := (lucas_binet_formulas_of_field repeatedParams (1 : ℚ) 1
      (by norm_num [repeatedParams]) (by norm_num [repeatedParams])).2 rfl n |>.1
    norm_num at hb
    exact_mod_cast hb
  constructor <;> norm_num [h]

-- Client examples for both branches.
example :
    (-2 : ℤ) * ∑ i ∈ Finset.Icc 1 3, lucasU nonzeroParams i =
      lucasU nonzeroParams 4 - 1 - 6 * lucasU nonzeroParams 3 :=
  (lucasU_sum_formula nonzeroParams 3).1 (by decide)

example :
    (2 - 1 : ℤ) * ∑ i ∈ Finset.Icc 1 3, lucasU zeroParams i = lucasU zeroParams 4 - 1 - 3 :=
  (lucasU_sum_formula zeroParams 3).2 (by decide)

private abbrev commonFactorParams : LucasSequenceParams := ⟨3, -18, by decide⟩

-- The first three terms are 1, 3, and 27. Their sum is 31, which is not divisible by 3.
example : ¬ (3 : ℤ) ∣ ∑ i ∈ Finset.Icc 1 3, lucasU commonFactorParams i := by
  have h12 : (1 : ℕ) ∉ ({2, 3} : Finset ℕ) := by decide
  rw [firstThree, Finset.sum_insert h12, Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
  rw [lucasU_one, lucasU_two_eq, lucasU_three_eq]
  decide

example (hnd : IsNondegenerateLucasPair commonFactorParams.p commonFactorParams.q) :
    ¬ (3 : ℤ) ∣ ∑ i ∈ Finset.Icc 1 3, lucasU commonFactorParams i :=
  not_dvd_lucasU_sum_of_gcd commonFactorParams hnd (by decide) 3 (by decide) (by decide)

end MathlibExtTest.LucasPeriodAverage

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

private abbrev arithmeticParams : LucasSequenceParams := ⟨2, 1, by decide⟩

-- The arithmetic Lucas sequence sums to 1035 at the lcm of the non-coprime moduli 9 and 15.
-- Check that sum independently, and apply the public theorem to the same moduli.
example : Nat.lcm 9 15 = 45 ∧ (∑ i ∈ Finset.Icc 1 45, lucasU arithmeticParams i) = 1035 ∧
    lucasAllAveragesIntegral arithmeticParams 45 := by
  have hU (j : ℕ) : lucasU arithmeticParams j = (j : ℤ) := by
    have h := degenerate_secondOrder_closedForms.affine (lucasU arithmeticParams)
      (fun k => by simpa only [arithmeticParams, one_mul] using lucasU_add_two arithmeticParams k) j
    simpa only [lucasU_zero, lucasU_one, mul_one, mul_zero, sub_zero] using h
  have hm : 9 ∈ lucasAverageSet arithmeticParams := by
    apply (mem_lucasAverageSet_iff_return_and_dvd_sum arithmeticParams 9).mpr
    simp only [hU, arithmeticParams, isCoprime_one_right, true_and]
    decide
  have havg : lucasAllAveragesIntegral arithmeticParams 15 := by
    apply (lucasAllAveragesIntegral_iff_dvd_lucas_sums arithmeticParams 15).mpr
    simp only [hU]
    decide
  have hper (w : ℕ → ℤ)
      (hw : ∀ k, w (k + 2) = arithmeticParams.p * w (k + 1) - arithmeticParams.q * w k)
      (k : ℕ) (_ : 1 ≤ k) : w (k + 15) ≡ w k [ZMOD 15] := by
    have ha := degenerate_secondOrder_closedForms.affine w
      (fun j => by simpa only [arithmeticParams, one_mul] using hw j)
    apply Int.modEq_iff_dvd.mpr
    refine ⟨w 0 - w 1, ?_⟩
    rw [ha k, ha (k + 15), Nat.cast_add]
    ring
  have hlcm : Nat.lcm 9 15 = 45 := by decide
  refine ⟨hlcm, ?_, hlcm ▸ lucasAllAveragesIntegral_lcm arithmeticParams 9 15
    (by decide) hper havg hm⟩
  simp only [hU]
  decide

end MathlibExtTest.LucasIntegralAveragesLcm
