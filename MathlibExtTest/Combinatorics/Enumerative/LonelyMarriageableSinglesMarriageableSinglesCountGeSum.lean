/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.LonelyMarriageableSinglesMarriageableSinglesCountGeSum
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Tests for the marriageable singles lower bound

The lower bounds at six and seven points have positive contributions. Individual summands
also check an empty arc, a one-point arc and a pair of two-point arcs.

Source: Julien Rouyer and Alain Ninet, *Two New Integer Sequences Related to Crossroads and
Catalan Numbers*, Journal of Integer Sequences 28 (2025), Article 25.1.1, Proposition 27.
-/

namespace MathlibExtTest.Combinatorics.Enumerative
namespace LonelyMarriageableSinglesMarriageableSinglesCountGeSum

open MetaMathlibExt

private def contribution (n i j : ℕ) : ℚ :=
  (∑ m ∈ Finset.range ((n + i - j - 1) / 2 + 1),
    1 / ((n : ℚ) + i - j - m) * zeroExtendedChoose ((n : ℤ) + i - j - 1) m *
      zeroExtendedChoose ((n : ℤ) + i - j - m - 2) ((m : ℤ) - 1)) *
    (∑ m ∈ Finset.range ((j - i - 1) / 2 + 1),
      1 / ((j : ℚ) - i - m) * zeroExtendedChoose ((j : ℤ) - i - 1) m *
        zeroExtendedChoose ((j : ℤ) - i - m - 2) ((m : ℤ) - 1))

example : contribution 6 2 3 = 0 := by
  norm_num [contribution, Finset.sum_range_succ, zeroExtendedChoose, Nat.choose]

example : contribution 6 1 3 = 0 := by
  norm_num [contribution, Finset.sum_range_succ, zeroExtendedChoose, Nat.choose]

example : contribution 6 1 6 = 0 := by
  norm_num [contribution, Finset.sum_range_succ, zeroExtendedChoose, Nat.choose]

example : contribution 6 2 6 = 0 := by
  norm_num [contribution, Finset.sum_range_succ, zeroExtendedChoose, Nat.choose]

example : contribution 6 2 5 = 1 := by
  norm_num [contribution, Finset.sum_range_succ, zeroExtendedChoose, Nat.choose]

example : (3 : ℚ) ≤ marriageableSinglesCount 6 := by
  have he : (∑ i ∈ Finset.Icc 1 5, ∑ j ∈ Finset.Icc (i + 1) 6,
      contribution 6 i j) = 3 := by
    norm_num [Finset.sum_Icc_succ_top]
    norm_num [contribution, Finset.sum_range_succ, zeroExtendedChoose, Nat.choose]
  have h := marriageableSinglesCount_ge_sum 6 (by decide)
  change (∑ i ∈ Finset.Icc 1 5, ∑ j ∈ Finset.Icc (i + 1) 6, contribution 6 i j) ≤ _ at h
  simpa only [he] using h

example : (7 : ℚ) ≤ marriageableSinglesCount 7 := by
  have he : (∑ i ∈ Finset.Icc 1 6, ∑ j ∈ Finset.Icc (i + 1) 7,
      contribution 7 i j) = 7 := by
    norm_num [Finset.sum_Icc_succ_top]
    norm_num [contribution, Finset.sum_range_succ, zeroExtendedChoose, Nat.choose]
  have h := marriageableSinglesCount_ge_sum 7 (by decide)
  change (∑ i ∈ Finset.Icc 1 6, ∑ j ∈ Finset.Icc (i + 1) 7, contribution 7 i j) ≤ _ at h
  simpa only [he] using h

end LonelyMarriageableSinglesMarriageableSinglesCountGeSum
end MathlibExtTest.Combinatorics.Enumerative
