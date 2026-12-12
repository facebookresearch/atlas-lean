/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.MetaAutomaticSequencesMetaAutomaticTwoComplexityTwoPow

/-! # Tests of the factor complexity of `ℳ₂` at powers of two -/

namespace MathlibExtTest.Combinatorics.Words.MetaAutomaticSequencesMetaAutomaticTwoComplexityTwoPow

open MetaMathlibExt

-- Base value in the divisible case: `p (2 ^ 3) = 5 * 2 ^ 2 - 2`.
example : wordFactorComplexity metaAutomaticTwo (2 ^ 3) = 18 := by
  have h := (metaAutomaticTwo_complexity_two_pow 3 (by decide)).1 (by decide)
  rw [h]
  decide

-- A later value in the divisible case: `p (2 ^ 6) = 5 * 2 ^ 5 - 2`.
example : wordFactorComplexity metaAutomaticTwo (2 ^ 6) = 158 := by
  have h := (metaAutomaticTwo_complexity_two_pow 6 (by decide)).1 (by decide)
  rw [h]
  decide

-- Non-divisible cases: `p (2 ^ 4) = 3 * 2 ^ 4 - 2` and `p (2 ^ 5) = 3 * 2 ^ 5 - 2`.
example : wordFactorComplexity metaAutomaticTwo (2 ^ 4) = 46 := by
  have h := (metaAutomaticTwo_complexity_two_pow 4 (by decide)).2.1 (by decide)
  rw [h]
  decide

example : wordFactorComplexity metaAutomaticTwo (2 ^ 5) = 94 := by
  have h := (metaAutomaticTwo_complexity_two_pow 5 (by decide)).2.1 (by decide)
  rw [h]
  decide

-- The recurrence computes `p (2 ^ 7)` from `p (2 ^ 4)`, matching the closed form.
example : wordFactorComplexity metaAutomaticTwo (2 ^ 7) = 382 := by
  have hrec := (metaAutomaticTwo_complexity_two_pow 4 (by decide)).2.2
  have h4 := (metaAutomaticTwo_complexity_two_pow 4 (by decide)).2.1 (by decide)
  rw [show (4:ℕ) + 3 = 7 from rfl] at hrec
  rw [hrec, h4]
  decide

end MathlibExtTest.Combinatorics.Words.MetaAutomaticSequencesMetaAutomaticTwoComplexityTwoPow
