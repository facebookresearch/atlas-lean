/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityLucasRankOfAppearanceEqLcmAndIsSuperPseudoprimeIff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import MathlibExt.NumberTheory.Recurrences.DegenerateLucasParameters

/-!
# Tests for rank of appearance and super Lucas pseudoprimes

Positive prime-power instances include an exponent strictly below the plateau endpoint.
The Fibonacci instance with two distinct prime factors exercises the negative criterion.

## References

- Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
  INTEGERS 25 (2025), Article A107, Theorem 3.16.
-/

namespace MathlibExtTest.NumberTheory.Recurrences.LucasSequenceDivisibilityLucasRankOfAppearanceEqLcmAndIsSuperPseudoprimeIff

open MetaMathlibExt

private theorem nondegenerate (L : LucasSequenceParams) (hp : L.p ≠ 0)
    (hD : 0 < L.p ^ 2 - 4 * L.q) : IsNondegenerateLucasPair L.p L.q := by
  refine ⟨L.q_ne_zero, fun α β hs hprod hfin => ?_⟩
  have hcases := lucas_degenerate_cases L.p L.q α β hs hprod (lucasU L) (lucasV L)
    ⟨lucasU_zero L, lucasU_one L, lucasU_add_two L⟩ (lucasV_zero L)
    (lucasV_one L) (lucasV_add_two L) (Or.inr hfin)
  rcases hcases with hzero | ⟨M, _, h | h | h | h | h⟩
  · exact L.q_ne_zero hzero.1
  · omega
  · exact hp h.2.1
  · nlinarith only [hD, h.2.2.2, sq_nonneg M]
  · nlinarith only [hD, h.2.2.2, sq_nonneg M]
  · nlinarith only [hD, h.2.2.2, sq_nonneg M]

private theorem rank_certificate (L : LucasSequenceParams) (n r : ℕ) (hr : 0 < r)
    (hdiv : (n : ℤ) ∣ lucasU L r)
    (hsmall : ∀ k ∈ Finset.range r, 0 < k → ¬ (n : ℤ) ∣ lucasU L k) :
    lucasRankOfAppearance L n = r := by
  have hle := lucasRankOfAppearance_le_of_dvd L hr hdiv
  have hspec := lucasRankOfAppearance_spec L ⟨r, hr, hdiv⟩
  by_contra hne
  exact hsmall _ (Finset.mem_range.mpr (lt_of_le_of_ne hle hne)) hspec.1 hspec.2

private theorem rank_excluded (L : LucasSequenceParams) (n r : ℕ) (hr : 0 < r)
    (hdiv : ¬ (n : ℤ) ∣ lucasU L r) : lucasRankOfAppearance L n ≠ r := by
  intro heq
  have hpos : 0 < lucasRankOfAppearance L n := by omega
  have hspec := Nat.sInf_mem (Nat.nonempty_of_pos_sInf hpos)
  exact hdiv (heq ▸ hspec.2)

private def fourNegOne : LucasSequenceParams := ⟨4, -1, by decide⟩

private theorem rank_three : lucasRankOfAppearance fourNegOne 3 = 4 :=
  rank_certificate fourNegOne 3 4 (by decide) (by decide) (by decide)

private theorem rank_nine : lucasRankOfAppearance fourNegOne 9 = 4 :=
  rank_certificate fourNegOne 9 4 (by decide) (by decide) (by decide)

private theorem nine_plateau : ∀ p ∈ (9 : ℕ).primeFactors,
    lucasRankOfAppearance fourNegOne (p ^ 2) = lucasRankOfAppearance fourNegOne p ∧
      lucasRankOfAppearance fourNegOne (p ^ (2 + 1)) ≠ lucasRankOfAppearance fourNegOne p ∧
        (9 : ℕ).factorization p ≤ 2 := by
  have hf : (9 : ℕ).primeFactors = {3} := by
    simpa only [show (3 : ℕ) ^ 2 = 9 by decide] using
      Nat.primeFactors_prime_pow (k := 2) (p := 3) (by decide) (by norm_num)
  intro p hp
  simp only [hf, Finset.mem_singleton] at hp
  subst p
  refine ⟨rank_nine.trans rank_three.symm, ?_, by
    rw [show (9 : ℕ) = 3 ^ 2 by decide,
      Nat.Prime.factorization_pow (by norm_num : Nat.Prime 3)]
    norm_num⟩
  rw [rank_three]
  exact rank_excluded fourNegOne 27 4 (by decide) (by decide)

example : lucasRankOfAppearance fourNegOne 9 = 4 ∧
    IsSuperPseudoprime fourNegOne (IsLucasPseudoprime fourNegOne) 9 := by
  have h := lucasRankOfAppearance_eq_lcm_and_isSuperPseudoprime_iff fourNegOne
    (nondegenerate fourNegOne (by decide) (by decide)) 9 (by decide) (by decide)
    (by norm_num) (by decide) (fun _ => 2) nine_plateau
  refine ⟨rank_nine, h.2.mpr ?_⟩
  have hf : (9 : ℕ).primeFactors = {3} := by
    simpa only [show (3 : ℕ) ^ 2 = 9 by decide] using
      Nat.primeFactors_prime_pow (k := 2) (p := 3) (by decide) (by norm_num)
  simp only [hf, Finset.lcm_singleton, rank_three, Finset.mem_singleton]
  intro p hp
  subst p
  norm_num [fourNegOne, Int.modEq_iff_dvd]

private def nineteenEighteen : LucasSequenceParams := ⟨19, 18, by decide⟩

private theorem rank_seven : lucasRankOfAppearance nineteenEighteen 7 = 3 :=
  rank_certificate nineteenEighteen 7 3 (by decide) (by decide) (by decide)

private theorem rank_fortyNine : lucasRankOfAppearance nineteenEighteen 49 = 3 :=
  rank_certificate nineteenEighteen 49 3 (by decide) (by decide) (by decide)

private theorem rank_threeFortyThree : lucasRankOfAppearance nineteenEighteen 343 = 3 :=
  rank_certificate nineteenEighteen 343 3 (by decide) (by decide) (by decide)

private theorem fortyNine_plateau : ∀ p ∈ (49 : ℕ).primeFactors,
    lucasRankOfAppearance nineteenEighteen (p ^ 3) = lucasRankOfAppearance nineteenEighteen p ∧
      lucasRankOfAppearance nineteenEighteen (p ^ (3 + 1)) ≠
        lucasRankOfAppearance nineteenEighteen p ∧ (49 : ℕ).factorization p ≤ 3 := by
  have hf : (49 : ℕ).primeFactors = {7} := by
    simpa only [show (7 : ℕ) ^ 2 = 49 by decide] using
      Nat.primeFactors_prime_pow (k := 2) (p := 7) (by decide) (by norm_num)
  intro p hp
  simp only [hf, Finset.mem_singleton] at hp
  subst p
  refine ⟨rank_threeFortyThree.trans rank_seven.symm, ?_, by
    rw [show (49 : ℕ) = 7 ^ 2 by decide,
      Nat.Prime.factorization_pow (by norm_num : Nat.Prime 7)]
    norm_num⟩
  rw [rank_seven]
  exact rank_excluded nineteenEighteen 2401 3 (by decide) (by decide)

example : (49 : ℕ).factorization 7 < 3 ∧
    lucasRankOfAppearance nineteenEighteen 49 = 3 ∧
    IsSuperPseudoprime nineteenEighteen (IsLucasPseudoprime nineteenEighteen) 49 := by
  have h := lucasRankOfAppearance_eq_lcm_and_isSuperPseudoprime_iff nineteenEighteen
    (nondegenerate nineteenEighteen (by decide) (by decide)) 49 (by decide) (by decide)
    (by norm_num) (by decide) (fun _ => 3) fortyNine_plateau
  refine ⟨?_, rank_fortyNine, h.2.mpr ?_⟩
  · rw [show (49 : ℕ) = 7 ^ 2 by decide,
      Nat.Prime.factorization_pow (by norm_num : Nat.Prime 7)]
    norm_num
  have hf : (49 : ℕ).primeFactors = {7} := by
    simpa only [show (7 : ℕ) ^ 2 = 49 by decide] using
      Nat.primeFactors_prime_pow (k := 2) (p := 7) (by decide) (by norm_num)
  simp only [hf, Finset.lcm_singleton, rank_seven, Finset.mem_singleton]
  intro p hp
  subst p
  norm_num [nineteenEighteen, Int.modEq_iff_dvd]

private def fibonacci : LucasSequenceParams := ⟨1, -1, by decide⟩

private theorem fibonacci_rank_three : lucasRankOfAppearance fibonacci 3 = 4 :=
  rank_certificate fibonacci 3 4 (by decide) (by decide) (by decide)

private theorem fibonacci_rank_seven : lucasRankOfAppearance fibonacci 7 = 8 :=
  rank_certificate fibonacci 7 8 (by decide) (by decide) (by decide)

private theorem twentyOne_plateau : ∀ p ∈ (21 : ℕ).primeFactors,
    lucasRankOfAppearance fibonacci (p ^ 1) = lucasRankOfAppearance fibonacci p ∧
      lucasRankOfAppearance fibonacci (p ^ (1 + 1)) ≠ lucasRankOfAppearance fibonacci p ∧
        (21 : ℕ).factorization p ≤ 1 := by
  have hf : (21 : ℕ).primeFactors = {3, 7} := by
    rw [show (21 : ℕ) = 3 * 7 by decide, Nat.primeFactors_mul (by decide) (by decide),
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 3),
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 7)]
    decide
  intro p hp
  simp only [hf, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · refine ⟨by simp, ?_, ?_⟩
    rw [fibonacci_rank_three]
    · exact rank_excluded fibonacci 9 4 (by decide) (by decide)
    · rw [show (21 : ℕ) = 3 * 7 by decide, Nat.factorization_mul (by decide) (by decide),
        Nat.Prime.factorization (by norm_num : Nat.Prime 3),
        Nat.Prime.factorization (by norm_num : Nat.Prime 7)]
      norm_num
  · refine ⟨by simp, ?_, ?_⟩
    rw [fibonacci_rank_seven]
    · exact rank_excluded fibonacci 49 8 (by decide) (by decide)
    · rw [show (21 : ℕ) = 3 * 7 by decide, Nat.factorization_mul (by decide) (by decide),
        Nat.Prime.factorization (by norm_num : Nat.Prime 3),
        Nat.Prime.factorization (by norm_num : Nat.Prime 7)]
      norm_num

example : lucasRankOfAppearance fibonacci 21 = 8 ∧
    ¬ IsSuperPseudoprime fibonacci (IsLucasPseudoprime fibonacci) 21 := by
  have h := lucasRankOfAppearance_eq_lcm_and_isSuperPseudoprime_iff fibonacci
    (nondegenerate fibonacci (by decide) (by decide)) 21 (by decide) (by decide)
    (by norm_num) (by decide) (fun _ => 1) twentyOne_plateau
  have hf : (21 : ℕ).primeFactors = {3, 7} := by
    rw [show (21 : ℕ) = 3 * 7 by decide, Nat.primeFactors_mul (by decide) (by decide),
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 3),
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 7)]
    decide
  have hlcm : (21 : ℕ).primeFactors.lcm (lucasRankOfAppearance fibonacci) = 8 := by
    rw [hf, Finset.lcm_insert, Finset.lcm_singleton, fibonacci_rank_three, fibonacci_rank_seven]
    decide
  refine ⟨h.1.trans hlcm, ?_⟩
  intro hs
  have hc := h.2.mp hs 3 (by rw [hf]; decide)
  rw [hlcm] at hc
  norm_num [fibonacci, Int.modEq_iff_dvd] at hc


end MathlibExtTest.NumberTheory.Recurrences.LucasSequenceDivisibilityLucasRankOfAppearanceEqLcmAndIsSuperPseudoprimeIff
