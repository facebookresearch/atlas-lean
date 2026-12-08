/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.UnitWeightedZeroSumConstantsExistsUnitWeightedZeroSumCard
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Tests for unit-weighted zero sums of even length

The examples cover a prime, powers of two, an odd prime power, and a modulus with two prime
factors, at the threshold and at a larger even length.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *On Unit-Weighted Zero-Sum Constants
of `ℤ_n`*, INTEGERS 24 (2024), Article A38 (arXiv:2203.02665).
-/

namespace MathlibExtTest.NumberTheory.UnitWeightedZeroSumConstantsExistsUnitWeightedZeroSumCard

open scoped ArithmeticFunction.Omega

example (x : Fin 3 → ZMod 7) :
    ∃ I : Finset (Fin 3), I.card = 2 ∧ ∃ a : Fin 3 → ZMod 7,
      (∀ i ∈ I, IsUnit (a i)) ∧ ∑ i ∈ I, a i * x i = 0 := by
  have hΩ : Ω 7 = 1 := ArithmeticFunction.cardFactors_apply_prime (by decide)
  have h := MetaMathlibExt.exists_unitWeightedZeroSum_card (n := 7) (m := 2)
    (by decide) (by decide)
  rw [hΩ] at h
  norm_num at h
  exact h x

example :
    ∃ I : Finset (Fin 11), I.card = 8 ∧ ∃ a : Fin 11 → ZMod 8,
      (∀ i ∈ I, IsUnit (a i)) ∧
        ∑ i ∈ I, a i * (![1, 2, 4, 4, 4, 0, 0, 0, 0, 0, 0] : Fin 11 → ZMod 8) i = 0 := by
  have hΩ : Ω 8 = 3 := ArithmeticFunction.cardFactors_apply_prime_pow (p := 2) (k := 3) (by decide)
  have h := MetaMathlibExt.exists_unitWeightedZeroSum_card (n := 8) (m := 8)
    (by decide) (by decide)
  rw [hΩ] at h
  norm_num at h
  exact h _

example :
    ∃ I : Finset (Fin 6), I.card = 4 ∧ ∃ a : Fin 6 → ZMod 9,
      (∀ i ∈ I, IsUnit (a i)) ∧
        ∑ i ∈ I, a i * (![1, 3, 3, 6, 6, 0] : Fin 6 → ZMod 9) i = 0 := by
  have hΩ : Ω 9 = 2 := ArithmeticFunction.cardFactors_apply_prime_pow (p := 3) (k := 2) (by decide)
  have h := MetaMathlibExt.exists_unitWeightedZeroSum_card (n := 9) (m := 4)
    (by decide) (by decide)
  rw [hΩ] at h
  norm_num at h
  exact h _

example (x : Fin 11 → ZMod 12) :
    ∃ I : Finset (Fin 11), I.card = 8 ∧ ∃ a : Fin 11 → ZMod 12,
      (∀ i ∈ I, IsUnit (a i)) ∧ ∑ i ∈ I, a i * x i = 0 := by
  have hΩ : Ω 12 = 3 := by
    rw [show 12 = 2 ^ 2 * 3 by norm_num,
      ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num)]
    rw [ArithmeticFunction.cardFactors_apply_prime_pow (p := 2) (k := 2) (by decide),
      ArithmeticFunction.cardFactors_apply_prime (p := 3) (by decide)]
  have h := MetaMathlibExt.exists_unitWeightedZeroSum_card (n := 12) (m := 8)
    (by decide) (by decide)
  rw [hΩ] at h
  norm_num at h
  exact h x

example (x : Fin 17 → ZMod 12) :
    ∃ I : Finset (Fin 17), I.card = 14 ∧ ∃ a : Fin 17 → ZMod 12,
      (∀ i ∈ I, IsUnit (a i)) ∧ ∑ i ∈ I, a i * x i = 0 := by
  have hΩ : Ω 12 = 3 := by
    rw [show 12 = 2 ^ 2 * 3 by norm_num,
      ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num)]
    rw [ArithmeticFunction.cardFactors_apply_prime_pow (p := 2) (k := 2) (by decide),
      ArithmeticFunction.cardFactors_apply_prime (p := 3) (by decide)]
  have h := MetaMathlibExt.exists_unitWeightedZeroSum_card (n := 12) (m := 14)
    (by decide) (by decide)
  rw [hΩ] at h
  norm_num at h
  exact h x

end MathlibExtTest.NumberTheory.UnitWeightedZeroSumConstantsExistsUnitWeightedZeroSumCard
