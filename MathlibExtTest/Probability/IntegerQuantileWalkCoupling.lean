/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.IntegerQuantileWalkCoupling
import Mathlib.Tactic

/-! # Integer quantile coupling for ordered walks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.48 and row evolution, pp. 35–36. Vadhan sets up random walks on finite directed graphs. The simultaneous order coupling and its endpoint certificate are derived here. -/

open MathlibExt.Probability.IntegerQuantileWalkCoupling
namespace IntegerQuantileWalkCouplingTest
-- Ticket zero leaves the state alone; ticket one sends both states to the top.
-- Hence coalescence need not happen on the first step but persists after it happens.
private def R (x t : Fin 2) := max x t
example : prefixCount (R 0) 0 = 1 ∧ prefixCount (R 1) 0 = 0 := by decide +kernel
example : follow R 0 [0,0] ≠ follow R 1 [0,0] ∧ follow R 0 [1,0] = follow R 1 [1,0] := by
  decide +kernel
end IntegerQuantileWalkCouplingTest
