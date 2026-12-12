/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FirstFrozenWalkHorizon
import Mathlib.Tactic

/-! # Earliest detectable frozen-environment horizon

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walk matrices, pp. 35–37; §4.3.2, walk powers, pp. 105–106. Vadhan composes walk transitions. The hidden binary environment and its first distinguishable horizon are proved here. -/

namespace FirstFrozenWalkHorizonTest
open MathlibExt.Probability.FirstFrozenWalkHorizon
example (D : Matrix Bool Bool ℝ) : excess 0 D 2=D*D+D*D := by
  simp [excess,pow_two]
end FirstFrozenWalkHorizonTest
