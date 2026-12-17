/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OneResetLagPairFibers
import Mathlib.Tactic

/-! # One terminal reset at two walk lags

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, transition matrices, p. 36. Vadhan evolves a walk by a transition matrix. The single terminal-reset experiment and its kernel/reset-law ambiguity are derived here. -/

namespace OneResetLagPairFibersTest
open MathlibExt.Probability.OneResetLagPairFibers

example : tables (fun i j : Bool ↦ if i=j then (1:ℝ) else 0) (1/2) (fun _ ↦ 1/2) true true=
    (3/4,3/4) := by norm_num [tables,Fintype.sum_bool]

end OneResetLagPairFibersTest
