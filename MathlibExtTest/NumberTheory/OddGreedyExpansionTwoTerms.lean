/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.OddGreedyExpansion
import MathlibExt.NumberTheory.OddGreedyExpansionTwoTerms

open MathlibExt.NumberTheory.OddGreedyExpansionWanted

-- Compute both greedy choices and the final remainder without the theorem under test.
example : MetaMathlibExt.IsOddGreedyChoice (8 / 15 : ℚ) 3 ∧
    MetaMathlibExt.IsOddGreedyChoice ((8 / 15 : ℚ) - 1 / 3) 5 ∧
    (8 / 15 : ℚ) - 1 / 3 - 1 / 5 = 0 := by
  refine ⟨(isOddGreedyChoice_iff 8 15 3 (by decide) (by decide) (by decide)).mpr (by decide),
    ?_, by norm_num⟩
  rw [show (8 / 15 : ℚ) - 1 / 3 = 1 / 5 by norm_num]
  exact (isOddGreedyChoice_iff 1 5 5 (by decide) (by decide) (by decide)).mpr (by decide)

-- In the parameterization, r = 9 contributes a single factor 3 of exponent one.
private theorem parameters_eight_fifteenths :
    padicValNat 2 (2 * 9) ≤ padicValNat 2 8 ∧
    (∏ p ∈ (9 : ℕ).primeFactors,
      p ^ ((padicValNat p (2 * 9) - padicValNat p 8 + 1) / 2)) = 3 := by
  have h9 : (9 : ℕ) = 3 ^ 2 := by decide
  have h8 : (8 : ℕ) = 2 ^ 3 := by decide
  have h18 : (2 * 9 : ℕ).factorization = Finsupp.single 2 1 + Finsupp.single 3 2 := by
    rw [h9, Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) (pow_ne_zero _ (by decide)),
      Nat.prime_two.factorization, Nat.prime_three.factorization_pow]
  have hf8 : (8 : ℕ).factorization = Finsupp.single 2 3 := by
    rw [h8, Nat.prime_two.factorization_pow]
  have hs9 : (9 : ℕ).primeFactors = {3} := by
    rw [h9, Nat.primeFactors_pow _ (by decide), Nat.prime_three.primeFactors]
  constructor
  · rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.multiplicity_eq_factorization Nat.prime_two,
      Nat.multiplicity_eq_factorization Nat.prime_two, h18, hf8]
    norm_num [Finsupp.add_apply, Finsupp.single_apply]
  · rw [hs9, Finset.prod_singleton, Nat.padicValNat_def, Nat.padicValNat_def,
      Nat.multiplicity_eq_factorization Nat.prime_three,
      Nat.multiplicity_eq_factorization Nat.prime_three, h18, hf8]
    norm_num [Finsupp.add_apply, Finsupp.single_apply]

-- Exercise the public theorem in the direction from parameters to an expansion.
example : ∃ x₁ x₂ : ℕ, MetaMathlibExt.IsOddGreedyChoice (8 / 15 : ℚ) x₁ ∧
    MetaMathlibExt.IsOddGreedyChoice ((8 / 15 : ℚ) - 1 / (x₁ : ℚ)) x₂ ∧
      (8 / 15 : ℚ) - 1 / (x₁ : ℚ) - 1 / (x₂ : ℚ) = 0 := by
  refine (twoTermOddGreedy_iff (8 / 15)).mpr
    ⟨8, 9, 0, by decide, by decide, by decide, parameters_eight_fifteenths.1, ?_⟩
  rw [parameters_eight_fifteenths.2]
  norm_num

-- Denominator one is allowed twice, including for a nonreduced representative 4 / 2.
example : MetaMathlibExt.IsOddGreedyChoice (4 / 2 : ℚ) 1 ∧
    MetaMathlibExt.IsOddGreedyChoice ((4 / 2 : ℚ) - 1 / 1) 1 ∧
    (4 / 2 : ℚ) - 1 / 1 - 1 / 1 = 0 := by
  refine ⟨(isOddGreedyChoice_iff 4 2 1 (by decide) (by decide) (by decide)).mpr (by decide),
    ?_, by norm_num⟩
  rw [show (4 / 2 : ℚ) - 1 / 1 = 1 / 1 by norm_num]
  exact (isOddGreedyChoice_iff 1 1 1 (by decide) (by decide) (by decide)).mpr (by decide)
