/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OrderedThresholdQueryCover
import Mathlib.Tactic

/-! # Adaptive ordered comparisons for numerical approximation

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, oracle queries and numerical approximation, pp. 24–25. Vadhan asks for approximation from oracle queries. This hidden-threshold query model and its exact finite answer-cover characterization are proved here. -/

open MathlibExt.Complexity.OrderedThresholdQueryCover
namespace OrderedThresholdQueryCoverTest
-- A single block suffices when each possible answer is exactly the same.
example (S : Finset ℕ) : Grid (fun _ ↦ 3) 0 S 1 := by
  refine ⟨fun _ ↦ 0,fun _ ↦ 3,?_,?_⟩ <;> simp
end OrderedThresholdQueryCoverTest
