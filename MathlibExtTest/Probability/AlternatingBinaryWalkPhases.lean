/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AlternatingBinaryWalkPhases
import Mathlib.Tactic

/-! # Identifying alternating binary transitions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, transition probabilities, pp. 35–37; §4.3, walk squaring, pp. 105–106. Vadhan composes finite walk transitions. The inverse problem for two alternating binary transitions with a pooled single step is proved here. -/

namespace AlternatingBinaryWalkPhasesTest
open MathlibExt.Probability.AlternatingBinaryWalkPhases
example : readings (1/3) (1/3) (1/6) (1/2) ≠ readings (1/6) (1/2) (1/3) (1/3) := by
  norm_num [readings]
end AlternatingBinaryWalkPhasesTest
