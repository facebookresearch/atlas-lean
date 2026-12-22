/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SaturatingConditionerOrderReversal
import Mathlib.Tactic

/-! # Order of two saturation-limited conditioning errors

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.4, pp. 59–60. Vadhan fixes random bits using conditional expectations. The selected child may instead lose by a bounded amount while its rival cannot exceed a common ceiling. -/

namespace SaturatingConditionerOrderReversalTest
open MathlibExt.Probability.SaturatingConditionerOrderReversal

example : step (3/4) 2 (step (1/4) 3 3) < step (1/4) 3 (step (3/4) 2 3) ∧
    step (1/4) 3 (step (3/4) 2 (7/2)) < step (3/4) 2 (step (1/4) 3 (7/2)) := by norm_num [step]

end SaturatingConditionerOrderReversalTest
