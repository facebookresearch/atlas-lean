/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.QuadraticDeadlineSwapCycle
import Mathlib.Tactic

/-! # Cyclic inspection preferences at a fixed elapsed time

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, independent repetitions, pp. 22–23. Vadhan studies repeated independent trials. Here successful inspections stop a search and a quadratic terminal-time charge determines the local order preference. -/

namespace QuadraticDeadlineSwapCycleTest
open MathlibExt.Probability.QuadraticDeadlineSwapCycle

example : prefer 0 1 2 (6/5) 1 < 0 ∧ prefer 6 1 2 (6/5) 1 > 0 := by norm_num [prefer]

end QuadraticDeadlineSwapCycleTest
