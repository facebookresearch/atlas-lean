/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.ShortEgyptianFractions.MinimumLength

@[expose] public section

namespace EgyptianFraction

/-- **The minimum Egyptian length is attained.** For natural numbers `1 ≤ a < b`, let
`egyptianLength a b` be the natural infimum of the lengths of strictly increasing denominator
tuples with every denominator at least two and reciprocal sum `a / b` in `ℚ`. There is such
a tuple at this length, and this length is at most every other exact expansion length.
The input fraction need not be reduced.

Source: OpenAI, [`EgyptianFractions.lean`, minimum theorem](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/EgyptianFractions.lean#L48-L56)
and [exact-expansion and infimum definitions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/EgyptianFractions.lean#L11-L23). -/
theorem_wanted egyptian_length_is_minimum_wanted (a b : ℕ) (ha : 1 ≤ a) (hab : a < b) :
    IsLeast (expansionLengths ((a : ℚ) / b)) (egyptianLength a b)

end EgyptianFraction
