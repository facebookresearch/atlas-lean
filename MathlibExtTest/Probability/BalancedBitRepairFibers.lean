/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BalancedBitRepairFibers
import Mathlib.Tactic

/-! # Least-change conditionally fair bits

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.2.1, Definition 6.16, p. 178. Vadhan tests uniformity jointly with a public seed. Here a public ticket label and an initial proposed bit are given, and the optimum is over deterministic repairs of that bit. -/

open MathlibExt.Probability.BalancedBitRepairFibers Finset
namespace BalancedBitRepairFibersTest
-- Three old ones among four tickets: a fair repair drops exactly one of the three.
-- There are three optimal repairs; flipping a zero as well needlessly raises the cost.
example : (choices (univ : Finset (Fin 4)) {0,1,2} 2).card=3 ∧
    edits ({0,1,2} : Finset (Fin 4)) {0,1}=1 := by decide +kernel
end BalancedBitRepairFibersTest
