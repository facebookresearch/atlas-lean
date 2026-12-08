/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Order.Fin.Tuple
import MathlibExt.Combinatorics.Additive.BoundedSubsetSumsCardBoundedSubsequenceSumsGeMixedSignZero

/-!
# Tests for mixed-sign bounded subsequence sums containing zero

Repeated negative, zero, and positive terms exercise the universal bound and existential
sharpness conclusion on asymmetric and equal-sized sign blocks. Independent enumeration
checks strict inequality and equality, including the contribution of existing zeros to padding.

## References

* Raj Kumar Mistri, *Subset and Subsequence Sums with Bounded Numbers of Terms*,
  INTEGERS 24 (2024), Article A116, Theorem 16.
-/

namespace MathlibExtTest.Combinatorics.Additive

namespace BoundedSubsetSumsCardBoundedSubsequenceSumsGeMixedSignZero

open MetaMathlibExt

private def asymmetricCapacity : Fin 4 → ℕ := Fin.append ![2] (Fin.cons 4 ![2, 1])

example : yangChenBound asymmetricCapacity 6 = 7 := by decide +kernel

example : yangChenBound (Fin.append ![2] (Fin.cons 2 ![2, 1])) 6 = 4 := by decide +kernel

example : boundedSubsequenceSums 4 1 (repetitionSequence ![(-2 : ℤ)] ![2] +
    Multiset.replicate 2 0 + repetitionSequence ![3, 8] ![2, 1]) =
    {-4, -1, 1, 2, 4, 6, 7, 9, 10, 11, 12, 14} := by decide +kernel

example : yangChenBound asymmetricCapacity 6 <
    (boundedSubsequenceSums 4 1 (repetitionSequence ![(-2 : ℤ)] ![2] +
      Multiset.replicate 2 0 + repetitionSequence ![3, 8] ![2, 1])).card := by decide +kernel

example : boundedSubsequenceSums 4 1 (repetitionSequence ![(-1 : ℤ)] ![2] +
    Multiset.replicate 2 0 + repetitionSequence ![1, 2] ![2, 1]) =
    {-2, -1, 0, 1, 2, 3, 4} := by decide +kernel

example : ((boundedSubsequenceSums 4 1 (repetitionSequence ![(-1 : ℤ)] ![2] +
    Multiset.replicate 2 0 + repetitionSequence ![1, 2] ![2, 1])).card : ℤ) =
    yangChenBound asymmetricCapacity 6 := by decide +kernel

example : yangChenBound asymmetricCapacity 6 ≤
    (boundedSubsequenceSums 4 1 (repetitionSequence ![(-2 : ℤ)] ![2] +
      Multiset.replicate 2 0 + repetitionSequence ![3, 8] ![2, 1])).card :=
  (card_boundedSubsequenceSums_ge_mixedSign_zero (n := 1) (p := 2) (by decide) (by decide)
    ![2] 2 ![2, 1] (by decide) (by decide) (by decide) 7 (by decide) 4 1
    (by decide) (by decide)).1 ![-2] ![3, 8]
    (by rw [Fin.strictMono_iff_lt_succ]; decide) (by decide)
    (by rw [Fin.strictMono_iff_lt_succ]; decide) (by decide)

private def balancedCapacity : Fin 5 → ℕ := Fin.append ![2, 1] (Fin.cons 4 ![1, 2])

example : yangChenBound balancedCapacity 6 = 11 := by decide +kernel

example : ((boundedSubsequenceSums 4 2 (repetitionSequence ![(-2 : ℤ), -1] ![2, 1] +
    Multiset.replicate 2 0 + repetitionSequence ![1, 2] ![1, 2])).card : ℤ) =
    yangChenBound balancedCapacity 6 := by decide +kernel

example : yangChenBound balancedCapacity 6 ≤
    (boundedSubsequenceSums 4 2 (repetitionSequence ![(-4 : ℤ), -1] ![2, 1] +
      Multiset.replicate 2 0 + repetitionSequence ![2, 5] ![1, 2])).card :=
  (card_boundedSubsequenceSums_ge_mixedSign_zero (n := 2) (p := 2) (by decide) (by decide)
    ![2, 1] 2 ![1, 2] (by decide) (by decide) (by decide) 8 (by decide) 4 2
    (by decide) (by decide)).1 ![-4, -1] ![2, 5]
    (by rw [Fin.strictMono_iff_lt_succ]; decide) (by decide)
    (by rw [Fin.strictMono_iff_lt_succ]; decide) (by decide)

example : ∃ (c : Fin 2 → ℤ) (d : Fin 2 → ℤ), StrictMono c ∧ (∀ i, c i < 0) ∧
    StrictMono d ∧ (∀ j, 0 < d j) ∧
    ((boundedSubsequenceSums 4 2 (repetitionSequence c ![2, 1] + Multiset.replicate 2 0 +
      repetitionSequence d ![1, 2])).card : ℤ) = 11 := by
  have hbound : yangChenBound balancedCapacity 6 = 11 := by decide +kernel
  rw [← hbound]
  exact (card_boundedSubsequenceSums_ge_mixedSign_zero (n := 2) (p := 2) (by decide) (by decide)
    ![2, 1] 2 ![1, 2] (by decide) (by decide) (by decide) 8 (by decide) 4 2
    (by decide) (by decide)).2

end BoundedSubsetSumsCardBoundedSubsequenceSumsGeMixedSignZero

end MathlibExtTest.Combinatorics.Additive
