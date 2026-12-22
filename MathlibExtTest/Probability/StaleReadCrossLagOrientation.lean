/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.StaleReadCrossLagOrientation
import Mathlib.Tactic

/-! # Independent stale reads of a binary walk

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk transition matrices, p. 36. Vadhan represents a walk through its transition matrix. This delay-and-gain inverse from same-time replicas and ordered lags is derived here. -/

namespace StaleReadCrossLagOrientationTest
open MathlibExt.Probability.StaleReadCrossLagOrientation

example : scan (1/2) (fun _ : Bool ↦ 1/2) (fun _ ↦ 1) false true=(3/4,9/16,9/32) := by
  norm_num [scan]

end StaleReadCrossLagOrientationTest
