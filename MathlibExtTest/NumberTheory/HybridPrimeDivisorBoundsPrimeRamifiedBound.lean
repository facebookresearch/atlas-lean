/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HybridPrimeDivisorBoundsPrimeRamifiedBound
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import MathlibExt.NumberTheory.Cyclotomic.CommonPrimeDivisorEvalPow
import MathlibExt.NumberTheory.Cyclotomic.ComposedFactorization
import MathlibExt.NumberTheory.Cyclotomic.PrimeDivisorCongruence
import MathlibExt.NumberTheory.Cyclotomic.PrimePowerDivisibility
import MathlibExt.NumberTheory.Cyclotomic.TwoPowRamifiedBound
import MathlibExt.NumberTheory.HybridPrimeDivisorBoundsHybridBoundPrimeDivisors
import MathlibExt.NumberTheory.HybridPrimeDivisorBoundsPrimeHybridBound
import MathlibExt.NumberTheory.HybridPrimeDivisorBoundsLtSixteenIffProdFirstPrimesLt

/-! # Tests for the `p`-ramified bound -/

namespace MathlibExtTest.NumberTheory.HybridPrimeDivisorBoundsPrimeRamifiedBound

-- p = 3, x = 2: 2^3 - 1 = 7, so ω = 1, 3 ∤ 7 and b = 1 (then-branch, k = 0).
example : ∃ k < 1,
    if k ≤ 1 then
      (∀ i < k, 0 < Nat.nth (fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) i) ∧
      1 + ∏ i ∈ Finset.range k, Nat.nth (fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) i ≤ 2 ∧
      1 + (∏ i ∈ Finset.range k, Nat.nth (fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) i) *
        ∏ j ∈ Finset.range (1 - k), Nat.nth (fun ρ => ρ.Prime ∧ Nat.ModEq 3 ρ 1) j ≤ 2 ^ 3
    else
      (∀ i ≤ k, i ≠ 1 → 0 < Nat.nth (fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) i) ∧
      1 + ∏ i ∈ (Finset.range (k + 1)).erase 1,
        Nat.nth (fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) i ≤ 2 ∧
      1 + (∏ i ∈ (Finset.range (k + 1)).erase 1,
        Nat.nth (fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) i) *
        ∏ j ∈ Finset.range (1 - k), Nat.nth (fun ρ => ρ.Prime ∧ Nat.ModEq 3 ρ 1) j ≤ 2 ^ 3 := by
  have h7 : ((2 ^ 3 - 1).primeFactors.card = 1) := by
    have h21 : (2 ^ 3 - 1 : ℕ) = 7 := by decide
    rw [h21, Nat.prime_seven.primeFactors]
    decide
  have hb : Nat.nth (fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) 1 = 3 := by
    have hP3 : (fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) 3 := ⟨Nat.prime_three, by decide⟩
    have hc : Nat.count (fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) 3 = 1 := by decide
    have h := Nat.nth_count (p := fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) hP3
    rw [hc] at h
    exact h
  have h := (MetaMathlibExt.prime_ramified_bound Nat.prime_three (by decide : 1 < 2) hb).1
    (by decide : ¬ 3 ∣ 2 ^ 3 - 1)
  rw [h7] at h
  exact h

-- p = 3, x = 11: 11^3 - 1 = 1330 = 2 * 5 * 7 * 19, so ω = 4, 3 ∤ 1330 and b = 1
-- (else-branch, k = 2).
example : ∃ k < 4,
    if k ≤ 1 then
      (∀ i < k, 0 < Nat.nth (fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) i) ∧
      1 + ∏ i ∈ Finset.range k, Nat.nth (fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) i ≤ 11 ∧
      1 + (∏ i ∈ Finset.range k, Nat.nth (fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) i) *
        ∏ j ∈ Finset.range (4 - k), Nat.nth (fun ρ => ρ.Prime ∧ Nat.ModEq 3 ρ 1) j ≤ 11 ^ 3
    else
      (∀ i ≤ k, i ≠ 1 → 0 < Nat.nth (fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) i) ∧
      1 + ∏ i ∈ (Finset.range (k + 1)).erase 1,
        Nat.nth (fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) i ≤ 11 ∧
      1 + (∏ i ∈ (Finset.range (k + 1)).erase 1,
        Nat.nth (fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) i) *
        ∏ j ∈ Finset.range (4 - k), Nat.nth (fun ρ => ρ.Prime ∧ Nat.ModEq 3 ρ 1) j ≤ 11 ^ 3 := by
  have h1330 : ((11 ^ 3 - 1).primeFactors.card = 4) := by
    have h111 : (11 ^ 3 - 1 : ℕ) = 2 * 5 * 7 * 19 := by decide
    rw [h111, Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide),
      Nat.prime_two.primeFactors, (by decide : Nat.Prime 5).primeFactors,
      Nat.prime_seven.primeFactors, (by decide : Nat.Prime 19).primeFactors]
    decide
  have hb : Nat.nth (fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) 1 = 3 := by
    have hP3 : (fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) 3 := ⟨Nat.prime_three, by decide⟩
    have hc : Nat.count (fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) 3 = 1 := by decide
    have h := Nat.nth_count (p := fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) hP3
    rw [hc] at h
    exact h
  have h := (MetaMathlibExt.prime_ramified_bound Nat.prime_three (by decide : 1 < 11) hb).1
    (by decide : ¬ 3 ∣ 11 ^ 3 - 1)
  rw [h1330] at h
  exact h

-- p = 3, x = 4: 4^3 - 1 = 63 = 3^2 * 7, so ω = 2, 3 ∣ 63 and b = 1 (then-branch, k = 1).
example : ∃ k, 0 < k ∧ k < 2 ∧
    if k ≤ 1 then
      (∀ i < k - 1, 0 < Nat.nth (fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) i) ∧
      1 + 3 * ∏ i ∈ Finset.range (k - 1),
        Nat.nth (fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) i ≤ 4 ∧
      1 + 3 ^ 2 * (∏ i ∈ Finset.range (k - 1),
        Nat.nth (fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) i) *
        ∏ j ∈ Finset.range (2 - k), Nat.nth (fun ρ => ρ.Prime ∧ Nat.ModEq 3 ρ 1) j ≤ 4 ^ 3
    else
      (∀ i < k, 0 < Nat.nth (fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) i) ∧
      1 + ∏ i ∈ Finset.range k, Nat.nth (fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) i ≤ 4 ∧
      1 + 3 * (∏ i ∈ Finset.range k, Nat.nth (fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) i) *
        ∏ j ∈ Finset.range (2 - k), Nat.nth (fun ρ => ρ.Prime ∧ Nat.ModEq 3 ρ 1) j ≤ 4 ^ 3 := by
  have h63 : ((4 ^ 3 - 1).primeFactors.card = 2) := by
    have h41 : (4 ^ 3 - 1 : ℕ) = 63 := by decide
    rw [h41]
    have h63e : (63 : ℕ) = 3 ^ 2 * 7 := by decide
    rw [h63e, Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_pow _ (by decide),
      Nat.prime_three.primeFactors, Nat.prime_seven.primeFactors]
    decide
  have hb : Nat.nth (fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) 1 = 3 := by
    have hP3 : (fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) 3 := ⟨Nat.prime_three, by decide⟩
    have hc : Nat.count (fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) 3 = 1 := by decide
    have h := Nat.nth_count (p := fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) hP3
    rw [hc] at h
    exact h
  have h := (MetaMathlibExt.prime_ramified_bound Nat.prime_three (by decide : 1 < 4) hb).2
    (by decide : 3 ≠ 2) (by decide : 3 ∣ 4 ^ 3 - 1)
  rw [h63] at h
  exact h

-- p = 3, x = 7: 7^3 - 1 = 342 = 2 * 3^2 * 19, so ω = 3, 3 ∣ 342 and b = 1
-- (else-branch, k = 2).
example : ∃ k, 0 < k ∧ k < 3 ∧
    if k ≤ 1 then
      (∀ i < k - 1, 0 < Nat.nth (fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) i) ∧
      1 + 3 * ∏ i ∈ Finset.range (k - 1),
        Nat.nth (fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) i ≤ 7 ∧
      1 + 3 ^ 2 * (∏ i ∈ Finset.range (k - 1),
        Nat.nth (fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) i) *
        ∏ j ∈ Finset.range (3 - k), Nat.nth (fun ρ => ρ.Prime ∧ Nat.ModEq 3 ρ 1) j ≤ 7 ^ 3
    else
      (∀ i < k, 0 < Nat.nth (fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) i) ∧
      1 + ∏ i ∈ Finset.range k, Nat.nth (fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) i ≤ 7 ∧
      1 + 3 * (∏ i ∈ Finset.range k, Nat.nth (fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) i) *
        ∏ j ∈ Finset.range (3 - k), Nat.nth (fun ρ => ρ.Prime ∧ Nat.ModEq 3 ρ 1) j ≤ 7 ^ 3 := by
  have h342 : ((7 ^ 3 - 1).primeFactors.card = 3) := by
    have h71 : (7 ^ 3 - 1 : ℕ) = 2 * 3 ^ 2 * 19 := by decide
    rw [h71, Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_pow _ (by decide),
      Nat.prime_two.primeFactors, Nat.prime_three.primeFactors,
      (by decide : Nat.Prime 19).primeFactors]
    decide
  have hb : Nat.nth (fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) 1 = 3 := by
    have hP3 : (fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) 3 := ⟨Nat.prime_three, by decide⟩
    have hc : Nat.count (fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) 3 = 1 := by decide
    have h := Nat.nth_count (p := fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) hP3
    rw [hc] at h
    exact h
  have h := (MetaMathlibExt.prime_ramified_bound Nat.prime_three (by decide : 1 < 7) hb).2
    (by decide : 3 ≠ 2) (by decide : 3 ∣ 7 ^ 3 - 1)
  rw [h342] at h
  exact h

end MathlibExtTest.NumberTheory.HybridPrimeDivisorBoundsPrimeRamifiedBound
