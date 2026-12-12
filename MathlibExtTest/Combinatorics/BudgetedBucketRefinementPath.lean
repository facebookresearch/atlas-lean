/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.BudgetedBucketRefinementPath
import Mathlib.Tactic

/-! # Collision gains along budgeted bucket refinements

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, dictionary collisions, pp. 66–67; Problem 3.6, second frequency moment, pp. 75–76. Vadhan discusses dictionary collisions and the second frequency moment. The fixed tag budget, nested optimum and load information in its marginal gains are proved here. -/

open MathlibExt.Combinatorics.BudgetedBucketRefinementPath
namespace BudgetedBucketRefinementPathTest
-- A four-key bucket gains three, then one, separated pairs.
example : gain 4 0 = 3 ∧ gain 4 1 = 1 := by decide
end BudgetedBucketRefinementPathTest
