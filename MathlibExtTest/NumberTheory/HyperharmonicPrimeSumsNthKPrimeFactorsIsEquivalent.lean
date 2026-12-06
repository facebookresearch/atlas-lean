/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.HyperharmonicPrimeSumsNthKPrimeFactorsIsEquivalent

/-!
# Tests for the asymptotics of numbers with k prime factors

The examples derive bounds for both enumerations and their logarithmically weighted versions,
including `k = 2`, `k = 3`, and the prime enumeration.

Source: Rusen Li, *Sums over Primes II*, Journal of Integer Sequences 27 (2024),
Article 24.4.1, Lemma 8 (`jis-2024-24.4.1-lem-8`).
-/

namespace MathlibExtTest.NumberTheory.HyperharmonicPrimeSumsNthKPrimeFactorsIsEquivalent

open Asymptotics Filter

example :
    (fun n : ℕ => (Nat.nth (fun m => Squarefree m ∧ m.primeFactors.card = 2) (n - 1) : ℝ))
      =O[atTop]
    (fun n : ℕ => (Nat.nth (fun m => ArithmeticFunction.cardFactors m = 2) (n - 1) : ℝ)) :=
  (MetaMathlibExt.nth_kPrimeFactors_isEquivalent 2 (by decide)).1.isBigO

example :
    (fun n : ℕ => (Nat.nth (fun m => ArithmeticFunction.cardFactors m = 3) (n - 1) : ℝ))
      =O[atTop] fun n : ℕ => 2 * n * Real.log n / Real.log (Real.log n) ^ 2 := by
  simpa using (MetaMathlibExt.nth_kPrimeFactors_isEquivalent 3 (by decide)).2.1.isBigO

example :
    (fun n : ℕ =>
      (Nat.nth (fun m => Squarefree m ∧ m.primeFactors.card = 2) (n - 1) : ℝ) *
        Real.log (Real.log
          (Nat.nth (fun m => Squarefree m ∧ m.primeFactors.card = 2) (n - 1) : ℝ)))
      =O[atTop] fun n : ℕ =>
        (Nat.nth (fun m => ArithmeticFunction.cardFactors m = 2) (n - 1) : ℝ) *
          Real.log (Real.log
            (Nat.nth (fun m => ArithmeticFunction.cardFactors m = 2) (n - 1) : ℝ)) := by
  simpa using (MetaMathlibExt.nth_kPrimeFactors_isEquivalent 2 (by decide)).2.2.1.isBigO

example :
    (fun n : ℕ =>
      (Nat.nth (fun m => ArithmeticFunction.cardFactors m = 3) (n - 1) : ℝ) *
        Real.log (Real.log
          (Nat.nth (fun m => ArithmeticFunction.cardFactors m = 3) (n - 1) : ℝ)) ^ 2)
      =O[atTop] fun n : ℕ => 2 * n * Real.log n := by
  simpa using (MetaMathlibExt.nth_kPrimeFactors_isEquivalent 3 (by decide)).2.2.2.1.isBigO

example :
    (fun n : ℕ => (Nat.nth Nat.Prime (n - 1) : ℝ)) =O[atTop]
      fun n : ℕ => n * Real.log n :=
  (MetaMathlibExt.nth_kPrimeFactors_isEquivalent 2 (by decide)).2.2.2.2.isBigO

example :
    (fun n : ℕ => (Nat.nth (fun m => ArithmeticFunction.cardFactors m = 1) (n - 1) : ℝ))
      ~[atTop] fun n : ℕ => n * Real.log n := by
  simpa using (MetaMathlibExt.nth_kPrimeFactors_isEquivalent 1 (by decide)).2.2.2.1

end MathlibExtTest.NumberTheory.HyperharmonicPrimeSumsNthKPrimeFactorsIsEquivalent
