/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DualListUnseenCountRange
import Mathlib.Tactic

/-! # Unseen cell bounds from paired membership reports

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.3, counting a union by incidences, pp. 29–30. Vadhan counts a union by its witnessed members. The two-list sensitivity model for unwitnessed members and its exact integer bounds are proved here. -/

open MathlibExt.Probability.DualListUnseenCountRange
namespace DualListUnseenCountRangeTest
-- With overlap 2, exclusive counts 3 and 4, unit odds force 6 unlisted members.
example (z : ℕ) : compatible 2 3 4 1 1 1 z ↔ z=6 := by simp [compatible]; omega
end DualListUnseenCountRangeTest
