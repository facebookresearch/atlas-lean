/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MidpointTransitionScoreLoss
import Mathlib.Tactic

/-! # Strict information loss at a hidden walk midpoint

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walk transition matrices, pp. 35–37. Vadhan uses powers of finite transition matrices. The two-step score projection and its strict loss under positive transitions are proved here. -/

open MathlibExt.Probability.MidpointTransitionScoreLoss
namespace MidpointTransitionScoreLossTest
-- The full path score includes both transitions, even when the same row is visited twice.
example : pathScore (fun i j : Bool ↦ if i=j then 2 else -1) false true true=1 := by
  norm_num [pathScore]
end MidpointTransitionScoreLossTest
