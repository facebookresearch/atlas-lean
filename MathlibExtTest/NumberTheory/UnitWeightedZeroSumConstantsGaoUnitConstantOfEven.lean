/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.UnitWeightedZeroSumConstantsGaoUnitConstantOfEven

/-!
# Tests for the unit-weighted Erdős–Ginzburg–Ziv constant for even moduli

The examples exercise existence at the threshold and failure below it for a power of two
and an even modulus with an odd prime factor.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *On Unit-Weighted Zero-Sum Constants
of `ℤ_n`*, INTEGERS 24 (2024), Article A38 (arXiv:2203.02665).
-/

open scoped ArithmeticFunction.Omega

namespace MathlibExtTest.NumberTheory.UnitWeightedZeroSumConstantsGaoUnitConstantOfEven

example (x : Fin 11 → ZMod 8) :
    ∃ I : Finset (Fin 11), I.card = 8 ∧ ∃ a : Fin 11 → ZMod 8,
      (∀ i ∈ I, IsUnit (a i)) ∧ ∑ i ∈ I, a i * x i = 0 := by
  have h := (MetaMathlibExt.gao_unit_constant_of_even (n := 8) (by decide) (by decide)).1.2
  have hvalue : 8 + Ω 8 = 11 := by
    have hOmega : Ω 8 = 3 := by
      simpa using ArithmeticFunction.cardFactors_apply_prime_pow (k := 3) Nat.prime_two
    omega
  rw [hvalue] at h
  exact h x

example : ∃ x : Fin 10 → ZMod 8,
    ¬ ∃ I : Finset (Fin 10), I.card = 8 ∧ ∃ a : Fin 10 → ZMod 8,
      (∀ i ∈ I, IsUnit (a i)) ∧ ∑ i ∈ I, a i * x i = 0 := by
  by_contra! h
  have hleast := (MetaMathlibExt.gao_unit_constant_of_even (n := 8)
    (by decide) (by decide)).2 ⟨by decide, h⟩
  have hvalue : 8 + Ω 8 = 11 := by
    have hOmega : Ω 8 = 3 := by
      simpa using ArithmeticFunction.cardFactors_apply_prime_pow (k := 3) Nat.prime_two
    omega
  rw [hvalue] at hleast
  omega

example (x : Fin 15 → ZMod 12) :
    ∃ I : Finset (Fin 15), I.card = 12 ∧ ∃ a : Fin 15 → ZMod 12,
      (∀ i ∈ I, IsUnit (a i)) ∧ ∑ i ∈ I, a i * x i = 0 := by
  have h := (MetaMathlibExt.gao_unit_constant_of_even (n := 12) (by decide) (by decide)).1.2
  have hvalue : 12 + Ω 12 = 15 := by
    have hOmega : Ω 12 = 3 := by
      rw [show (12 : ℕ) = 3 * 2 ^ 2 by decide,
        ArithmeticFunction.cardFactors_mul (by decide) (by decide),
        ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 3),
        ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_two]
    omega
  rw [hvalue] at h
  exact h x

example : ∃ x : Fin 14 → ZMod 12,
    ¬ ∃ I : Finset (Fin 14), I.card = 12 ∧ ∃ a : Fin 14 → ZMod 12,
      (∀ i ∈ I, IsUnit (a i)) ∧ ∑ i ∈ I, a i * x i = 0 := by
  by_contra! h
  have hleast := (MetaMathlibExt.gao_unit_constant_of_even (n := 12)
    (by decide) (by decide)).2 ⟨by decide, h⟩
  have hvalue : 12 + Ω 12 = 15 := by
    have hOmega : Ω 12 = 3 := by
      rw [show (12 : ℕ) = 3 * 2 ^ 2 by decide,
        ArithmeticFunction.cardFactors_mul (by decide) (by decide),
        ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 3),
        ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_two]
    omega
  rw [hvalue] at hleast
  omega

end MathlibExtTest.NumberTheory.UnitWeightedZeroSumConstantsGaoUnitConstantOfEven
