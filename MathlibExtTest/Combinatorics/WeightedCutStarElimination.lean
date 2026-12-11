/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.WeightedCutStarElimination
import Mathlib.Tactic

/-! # Three-terminal elimination for weighted cuts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.4, Definition 2.37 and Computational Problem 2.38, p. 31. Vadhan defines the unweighted maximum cut problem. This exact weighted boundary reduction and the limitation at four terminals are derived here. -/

open MathlibExt.Combinatorics.WeightedCutStarElimination
namespace WeightedCutStarEliminationTest
-- Signed spokes 2,-3,4 give unequal benefits for fixing the three different singleton
-- boundary sides. Complementing an assignment leaves the optimized center score unchanged.
example : best 2 (-3) 4 false false false = 3 ∧ best 2 (-3) 4 false true false = 6 ∧
    best 2 (-3) 4 true false true = 6 := by norm_num [best,edge]
end WeightedCutStarEliminationTest
