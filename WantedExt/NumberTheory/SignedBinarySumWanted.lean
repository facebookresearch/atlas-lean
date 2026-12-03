/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Int.ModEq
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import MathlibExt.NumberTheory.SPerfect
public import MathlibExt.NumberTheory.SignedBinarySum
public import MathlibExt.NumberTheory.SignedBinarySumExistsFinsetIsSPerfectAndNotIsSPerfectOfIsPrimePow
public import MathlibExt.NumberTheory.SPerfectZeroMulSucc

namespace MetaMathlibExt

@[expose] public section


/-- There are infinitely many (positive) `{-1, m}`-perfect numbers for every
`m ≥ 1`.

Source: Ross, *A Perfect Number Generalization and Some Euclid-Euler Type Results*, JIS 27 (2024),
Article 24.7.5, Corollary 11 (`jis-2024-24.7.5-cor-11`). -/
public theorem_wanted setOf_isSPerfect_neg_one_infinite (m : ℕ) (hm : 1 ≤ m) :
    {n : ℕ | IsSPerfect {-1, (m : ℤ)} n}.Infinite

/-- Even `{-1, 1}`-perfect numbers: if `d ≥ 1` is odd and not a square, then
`2^k d` is `{-1, 1}`-perfect for all sufficiently large `k`; conversely, if
`2^k d` is `{-1, 1}`-perfect for some `k ≥ 0` and `d ≥ 1`, then `d` is not a
square.

Source: Ross, *A Perfect Number Generalization and Some Euclid-Euler Type Results*, JIS 27 (2024),
Article 24.7.5, Theorem 15 (`jis-2024-24.7.5-thm-15`). "All but finitely many
`k ≥ 1`" is written as "for all `k ≥ K`" for some `K`. -/
public theorem_wanted isSPerfect_neg_one_one_two_pow_mul_iff :
    (∀ d : ℕ, Odd d → ¬ IsSquare d →
      ∃ K, ∀ k ≥ K, IsSPerfect {-1, 1} (2 ^ k * d)) ∧
    (∀ k d : ℕ, 1 ≤ d → IsSPerfect {-1, 1} (2 ^ k * d) → ¬ IsSquare d)

end

end MetaMathlibExt
