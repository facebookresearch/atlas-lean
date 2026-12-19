/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AsynchronousCoordinateClockFibers
import Mathlib.Tactic

/-! # Distinguishing scheduling from local holding

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.3.2.2, independent product walks, pp. 106–107; §2.4.2, walk transitions, pp. 35–37. Vadhan describes simultaneous independent walks in the graph tensor product. The asynchronous scheduler with state-specific holding and its inverse are proved here. -/

open MathlibExt.Probability.AsynchronousCoordinateClockFibers
namespace AsynchronousCoordinateClockFibersTest
-- Equal halves in the two directions leave no room for local holding.
example : clocks (fun _ _ : Unit ↦ 1/2) (fun _ _ : Unit ↦ 1/2) (fun _ ↦ 1) (fun _ ↦ 1) := by
  norm_num [clocks]
end AsynchronousCoordinateClockFibersTest
