/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RealizableCombinatorialSequencesDoldRealizableDombTypeSum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests of Dold realizability of Domb-type sums

The Zagier specialization, binomial-power sums, asymmetric exponents, and Möbius transforms
at composite indices exercise the realizability theorem.
-/

namespace MathlibExtTest.NumberTheory.RealizableCombinatorialSequencesDoldRealizableDombTypeSum

open MetaMathlibExt

example : doldRealizable fun n => (zagierNumber n : ℤ) :=
  doldRealizable_dombTypeSum 1 1 1 (by decide)

example (r : ℕ) (hr : 1 ≤ r) :
    doldRealizable fun n => ((∑ k ∈ Finset.range (n + 1), n.choose k ^ r : ℕ) : ℤ) := by
  simpa [dombTypeSum] using doldRealizable_dombTypeSum r 0 0 hr

example : doldRealizable fun n => (dombTypeSum n 3 2 0 : ℤ) :=
  doldRealizable_dombTypeSum 3 2 0 (by decide)

example : (6 : ℤ) ∣ (zagierNumber 6 : ℤ) - zagierNumber 3 - zagierNumber 2 +
    zagierNumber 1 := by
  have h := doldRealizable_dvd (doldRealizable_dombTypeSum 1 1 1 (by decide)) 6 (by decide)
  have hdivisors : Nat.divisors 6 = {1, 2, 3, 6} := by decide
  have hmu : ArithmeticFunction.moebius 6 = (1 : ℤ) := by
    simpa [ArithmeticFunction.moebius_apply_prime Nat.prime_two,
      ArithmeticFunction.moebius_apply_prime Nat.prime_three] using
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
        (show Nat.Coprime 2 3 by decide)
  norm_num [hdivisors, ArithmeticFunction.moebius_apply_one,
    ArithmeticFunction.moebius_apply_prime Nat.prime_two,
    ArithmeticFunction.moebius_apply_prime Nat.prime_three, hmu] at h
  convert h using 1; simp only [zagierNumber]; ring

example : 0 ≤ (dombTypeSum 12 2 0 3 : ℤ) - dombTypeSum 6 2 0 3 -
    dombTypeSum 4 2 0 3 + dombTypeSum 2 2 0 3 := by
  have h := doldRealizable_nonneg (doldRealizable_dombTypeSum 2 0 3 (by decide)) 12 (by decide)
  have hdivisors : Nat.divisors 12 = {1, 2, 3, 4, 6, 12} := by decide
  have hmu4 : ArithmeticFunction.moebius 4 = (0 : ℤ) := by decide
  have hmu6 : ArithmeticFunction.moebius 6 = (1 : ℤ) := by
    simpa [ArithmeticFunction.moebius_apply_prime Nat.prime_two,
      ArithmeticFunction.moebius_apply_prime Nat.prime_three] using
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
        (show Nat.Coprime 2 3 by decide)
  have hmu12 : ArithmeticFunction.moebius 12 = (0 : ℤ) := by decide
  norm_num [hdivisors, ArithmeticFunction.moebius_apply_one,
    ArithmeticFunction.moebius_apply_prime Nat.prime_two,
    ArithmeticFunction.moebius_apply_prime Nat.prime_three, hmu4, hmu6, hmu12] at h
  convert h using 1; ring

end MathlibExtTest.NumberTheory.RealizableCombinatorialSequencesDoldRealizableDombTypeSum
