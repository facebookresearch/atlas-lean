/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.PathMinimumLatency.Waiting
import Mathlib.Data.Nat.Dist

/-! Serving a skipped intermediate stop reduces the prefix-delay sum. -/

namespace Cslib.Algorithms.Lean.PathMinimumLatency.WaitingTests

example : charge Nat.dist 0 [1,3,5] ≤ charge Nat.dist 0 [3,1,5] :=
  serve_on_way Nat.dist Nat.dist.triangle_inequality 0 1 3 [1,5] (by decide) (by decide)

example : charge Nat.dist 0 [1,3,5] = 9 ∧ charge Nat.dist 0 [3,1,5] = 17 := by decide

end Cslib.Algorithms.Lean.PathMinimumLatency.WaitingTests
