/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HyperharmonicPrimeSumsSumPowMulAlternatingHyperharmonicTypeIIIsEquivalent

/-!
# Tests for type II alternating hyperharmonic weighted power sums

The four asymptotic cases are specialized at `α = m = q = 2` and `k = r = 3`.
Additional cases cover exponent one, order one, and squarefree numbers with one prime factor.

Source: Rusen Li, *Sums over Primes II*, Journal of Integer Sequences 27 (2024),
Article 24.4.1, Theorem 14 (`jis-2024-24.4.1-thm-14`).
-/

namespace MathlibExtTest.NumberTheory
namespace HyperharmonicPrimeSumsSumPowMulAlternatingHyperharmonicTypeIIIsEquivalent

open MetaMathlibExt Asymptotics Filter Finset

example : (fun x : ℕ => ∑ l ∈ Icc 1 x,
    (Nat.nth Nat.Prime (l - 1) : ℝ) ^ 2 *
      signedIteratedPartialSum false (alternatingGeneralizedHarmonic 2) 3 l ^ 2) ~[atTop]
    fun x : ℕ => alternatingZeta 2 ^ 2 * (x : ℝ) ^ 7 * Real.log x ^ 2 / 28 := by
  convert (sum_pow_mul_alternatingHyperharmonic_typeII_isEquivalent
    (α := 2) (m := 2) (q := 2) (k := 3) (r := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 using 1
  norm_num

example : (fun x : ℕ => ∑ l ∈ (Icc 1 x).filter
    (fun l => Nat.nth Nat.Prime (l - 1) ≤ x),
    (Nat.nth Nat.Prime (l - 1) : ℝ) ^ 2 *
      signedIteratedPartialSum false (alternatingGeneralizedHarmonic 2) 3 l ^ 2) ~[atTop]
    fun x : ℕ => alternatingZeta 2 ^ 2 * (x : ℝ) ^ 7 / (28 * Real.log x ^ 5) := by
  convert (sum_pow_mul_alternatingHyperharmonic_typeII_isEquivalent
    (α := 2) (m := 2) (q := 2) (k := 3) (r := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.1 using 1
  norm_num

example : (fun x : ℕ => ∑ l ∈ Icc 1 x,
    (Nat.nth (fun t => Squarefree t ∧ t.primeFactors.card = 3) (l - 1) : ℝ) ^ 2 *
      signedIteratedPartialSum false (alternatingGeneralizedHarmonic 2) 3 l ^ 2) ~[atTop]
    fun x : ℕ => 4 * alternatingZeta 2 ^ 2 * (x : ℝ) ^ 7 * Real.log x ^ 2 /
      (28 * Real.log (Real.log x) ^ 4) := by
  convert (sum_pow_mul_alternatingHyperharmonic_typeII_isEquivalent
    (α := 2) (m := 2) (q := 2) (k := 3) (r := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.1 using 1
  norm_num

example : (fun x : ℕ => ∑ l ∈ (Icc 1 x).filter
    (fun l => Nat.nth (fun t => Squarefree t ∧ t.primeFactors.card = 3) (l - 1) ≤ x),
    (Nat.nth (fun t => Squarefree t ∧ t.primeFactors.card = 3) (l - 1) : ℝ) ^ 2 *
      signedIteratedPartialSum false (alternatingGeneralizedHarmonic 2) 3 l ^ 2) ~[atTop]
    fun x : ℕ => alternatingZeta 2 ^ 2 * (x : ℝ) ^ 7 * Real.log (Real.log x) ^ 10 /
      (896 * Real.log x ^ 5) := by
  convert (sum_pow_mul_alternatingHyperharmonic_typeII_isEquivalent
    (α := 2) (m := 2) (q := 2) (k := 3) (r := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2 using 1
  norm_num

example : (fun x : ℕ => ∑ l ∈ Icc 1 x,
    (Nat.nth Nat.Prime (l - 1) : ℝ) *
      signedIteratedPartialSum false (alternatingGeneralizedHarmonic 1) 1 l) ~[atTop]
    fun x : ℕ => Real.log 2 * (x : ℝ) ^ 2 * Real.log x / 2 := by
  simpa using (sum_pow_mul_alternatingHyperharmonic_typeII_isEquivalent
    (α := 1) (m := 1) (q := 1) (k := 1) (r := 1)
    le_rfl le_rfl le_rfl le_rfl le_rfl).1

example : (fun x : ℕ => ∑ l ∈ (Icc 1 x).filter
    (fun l => Nat.nth (fun t => Squarefree t ∧ t.primeFactors.card = 1) (l - 1) ≤ x),
    (Nat.nth (fun t => Squarefree t ∧ t.primeFactors.card = 1) (l - 1) : ℝ) *
      signedIteratedPartialSum false (alternatingGeneralizedHarmonic 1) 1 l) ~[atTop]
    fun x : ℕ => Real.log 2 * (x : ℝ) ^ 2 / (2 * Real.log x) := by
  simpa using (sum_pow_mul_alternatingHyperharmonic_typeII_isEquivalent
    (α := 1) (m := 1) (q := 1) (k := 1) (r := 1)
    le_rfl le_rfl le_rfl le_rfl le_rfl).2.2.2

end HyperharmonicPrimeSumsSumPowMulAlternatingHyperharmonicTypeIIIsEquivalent
end MathlibExtTest.NumberTheory
