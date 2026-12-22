/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OneOmissionMinimaxBias
import Mathlib.Tactic

/-! # Sharp finite bias under a single random omission

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23 and oracle sampling, pp. 24–25. Vadhan studies finite oracle averages and the effect of unread positions. The count-only omission experiment, feasibility contrast and its minimax bias are proved here. -/

open MathlibExt.Probability.OneOmissionMinimaxBias
namespace OneOmissionMinimaxBiasTest
-- Omitting uniformly from one marked and two unmarked items leaves mean count 2/3.
example : reading 3 (fun j ↦ (j:ℝ)) 1 = 2/3 := by norm_num [reading]
end OneOmissionMinimaxBiasTest
