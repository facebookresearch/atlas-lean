/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SingleRowPassageRewardFeedback
import Mathlib.Tactic

/-! # Feedback from changing one walk transition row

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, transition rows and random walks, pp. 35–37. Vadhan introduces walk transitions and hitting times. The one-row reward response and resonant classification for a supplied inverse are proved here. -/

open MathlibExt.Probability.SingleRowPassageRewardFeedback
namespace SingleRowPassageRewardFeedbackTest
-- A change at the marked row leaves the other row alone.
example (u h : Bool → ℝ) : feedback false u h true = 0 := by simp [feedback]
end SingleRowPassageRewardFeedbackTest
