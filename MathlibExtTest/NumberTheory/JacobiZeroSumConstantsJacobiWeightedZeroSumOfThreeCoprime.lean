/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.JacobiZeroSumConstantsJacobiWeightedZeroSumOfThreeCoprime
import Mathlib.Data.Nat.Squarefree

/-!
# Tests for Jacobi-weighted zero sums from three coprime terms

The prime example includes a zero entry. The composite examples have three coprime
terms modulo seven and exactly two modulo eleven, including a sequence scaled by a
unit that is nonsquare at both primes.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *Zero-Sum Constants Related to
the Jacobi Symbol*, Journal of Integer Sequences 27 (2024), Article 24.1.7,
Lemma 22 (`jis-2024-24.1.7-lem-22`).
-/

namespace MathlibExtTest.NumberTheory.JacobiZeroSumConstantsJacobiWeightedZeroSumOfThreeCoprime

open MetaMathlibExt

example : ∃ a : Fin 4 → ZMod 7, (∀ i, a i ∈ jacobiOneSet 7) ∧
    ∑ i, a i * (![1, 2, 3, 0] : Fin 4 → ZMod 7) i = 0 := by
  exact jacobi_weighted_zero_sum_of_three_coprime 7 4 (by decide +kernel) (by decide +kernel)
    ![1, 2, 3, 0] (by decide +kernel) (by decide +kernel)

example : ∃ a : Fin 3 → ZMod 77, (∀ i, a i ∈ jacobiOneSet 77) ∧
    ∑ i, a i * (![1, 1, 11] : Fin 3 → ZMod 77) i = 0 := by
  exact jacobi_weighted_zero_sum_of_three_coprime 77 3 (by decide +kernel) (by decide +kernel)
    ![1, 1, 11] (by decide +kernel) (by decide +kernel)

example : ∃ a : Fin 3 → ZMod 77, (∀ i, a i ∈ jacobiOneSet 77) ∧
    ∑ i, a i * (![6, 6, 66] : Fin 3 → ZMod 77) i = 0 := by
  exact jacobi_weighted_zero_sum_of_three_coprime 77 3 (by decide +kernel) (by decide +kernel)
    ![6, 6, 66] (by decide +kernel) (by decide +kernel)

end MathlibExtTest.NumberTheory.JacobiZeroSumConstantsJacobiWeightedZeroSumOfThreeCoprime
