/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.KleeneFactorization

/-! # Noncommuting words and nullable return blocks -/

namespace CSLibExtTest.KleeneFactorization

private def a := RegularExpression.char false
private def b := RegularExpression.char true

-- The leading a does not disappear, and sliding does not license commuting the factors.
example : [false,true,false] ∈ ((a*b).star*a).matches' ∧
    [false,true,false] ∉ ((b*a).star*a).matches' := by
  constructor
  · rw [← (KleeneFactorization.regex_factorizations a b).1, ← RegularExpression.rmatch_iff_matches']
    decide
  · rw [← RegularExpression.rmatch_iff_matches']
    decide

-- The first factor is nullable: separating at b must allow both an empty a-run between b's
-- and a nonempty final a-run after the last b.
example : [true,true,false,false] ∈ (((1+a).star*b).star*(1+a).star).matches' := by
  rw [← (KleeneFactorization.regex_factorizations (1+a) b).2.1,
    ← RegularExpression.rmatch_iff_matches']
  decide

example : ([] : List Bool) ∈ ((b.star*(0 : RegularExpression Bool)).star*b.star).matches' := by
  rw [← (KleeneFactorization.regex_factorizations (0 : RegularExpression Bool) b).2.2,
    ← RegularExpression.rmatch_iff_matches']
  decide

end CSLibExtTest.KleeneFactorization
