/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.MatchingLayerNeighborhoodGrowth
import Mathlib.Tactic

/-! # Neighborhood exposure in matching layers

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.1.1, Definition 4.3 and Theorem 4.4, pp. 82–83, including the independent perfect-matching variant. Vadhan discusses unions of random perfect matchings in random expander constructions. The exact hypergeometric transition and finite failure recurrence here concern a single fixed input set, not all small sets at once. -/

open MathlibExt.Combinatorics.MatchingLayerNeighborhoodGrowth Finset
namespace MatchingLayerNeighborhoodGrowthTest
-- On four vertices two independent pair images coincide in six of 36 histories. When
-- two vertices are already reached, the next pair adds zero, one, two in 1,4,1 ways.
example : extensions (range 4) 2 2 2 ∅=6 ∧ transition 4 2 2 1=4 ∧ transition 4 2 2 3=0 := by
  decide +kernel
end MatchingLayerNeighborhoodGrowthTest
