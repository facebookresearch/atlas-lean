/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.SplitPrimeEulerFactorsDominated
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime

/-!
# Domination of the Euler factors at split primes: API checks

The empty set of primes, the values of `g_S` for `S = {5, 13}`, and the bound for `D = -4`.
-/

@[expose] public section

open MetaMathlibExt MetaMathlibExt.AbsMoebiusKronecker MetaMathlibExt.SplitPrimeEulerFactors

/-- For the empty set of primes the product, and so the L-series of `g_∅`, is `1`. -/
example {D : ℤ} (hD : IsFundamentalDiscriminant D) (s : ℂ) (hs : 1 < s.re) :
    LSeries (fun n => (splitCoeff ∅ n : ℂ)) s = 1 := by
  rw [(splitPrime_eulerFactors_le_absMoebius_mul_kroneckerSym hD (S := ∅) (by simp)).1 s hs,
    Finset.prod_empty]

private theorem isFundamental_neg_four : IsFundamentalDiscriminant (-4) := by
  right
  refine ⟨-1, by norm_num, by simp, ?_⟩
  right
  decide

private theorem kroneckerSym_neg_four_five : kroneckerSym (-4) 5 = 1 := by
  rw [kroneckerSym_prime (-4) 5 (by norm_num)]
  norm_num [kroneckerAtPrime, show (5 : ℕ) ≠ 2 by decide]

private theorem kroneckerSym_neg_four_thirteen : kroneckerSym (-4) 13 = 1 := by
  rw [kroneckerSym_prime (-4) 13 (by norm_num)]
  norm_num [kroneckerAtPrime, show (13 : ℕ) ≠ 2 by decide]

private theorem primeFactors_sixtyFive : Nat.primeFactors 65 = {5, 13} := by
  rw [show (65 : ℕ) = 5 * 13 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num)]
  rfl

/-- The values of `g_S` for `S = {5, 13}`: `g_S(65) = 4` and `g_S(10) = 0`. -/
example : splitCoeff {5, 13} 65 = 4 ∧ splitCoeff {5, 13} 10 = 0 := by
  constructor
  · show (if 65 ≠ 0 ∧ Nat.primeFactors 65 ⊆ {5, 13} then 2 ^ (Nat.primeFactors 65).card else 0) = 4
    rw [primeFactors_sixtyFive]
    decide
  · show (if 10 ≠ 0 ∧ Nat.primeFactors 10 ⊆ {5, 13} then 2 ^ (Nat.primeFactors 10).card else 0) = 0
    rw [show (10 : ℕ) = 2 * 5 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num)]
    decide

/-- For `D = -4` the primes `5` and `13` split, and at `n = 65` the bound reads `4 ≤ ν_{-4}(65)`. -/
example : |splitCoeff {5, 13} 65| ≤ nu (-4) 65 :=
  (splitPrime_eulerFactors_le_absMoebius_mul_kroneckerSym isFundamental_neg_four
    (S := {5, 13}) (by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact ⟨by norm_num, kroneckerSym_neg_four_five⟩
      · exact ⟨by norm_num, kroneckerSym_neg_four_thirteen⟩)).2 65

#check @splitPrime_eulerFactors_le_absMoebius_mul_kroneckerSym
