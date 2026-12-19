/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ReflectedTernaryWalkVisibility
import Mathlib.Tactic

/-! # Visibility and reflection in ternary endpoint observations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk transition matrices, p. 36. Vadhan represents finite walks through transition probabilities. The reflected, uniformly contaminated ternary readout and its calibration are derived here. -/

namespace ReflectedTernaryWalkVisibilityTest
open MathlibExt.Probability.ReflectedTernaryWalkVisibility

example : readings 0 (1/2) (1/4) (1/3) = readings 0 (-1/2) (1/4) (-1/3) := by
  norm_num [readings]

end ReflectedTernaryWalkVisibilityTest
