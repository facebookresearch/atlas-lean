/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.IsolatedTagCrowdDepth
import Mathlib.Tactic

/-! # Unknown depth in isolated-tag sampling

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static hashing and bucket collisions, pp. 66–67. Vadhan discusses bucket collisions in a static directory. The three separately normalized isolation arms and their joint calibration are proved here. -/

namespace IsolatedTagCrowdDepthTest
open MathlibExt.Probability.IsolatedTagCrowdDepth
example : mass (1/4) (1/2) 2=9/128 ∧ mass (1/4) (1/2) 3=27/512 := by
  norm_num [mass]
end IsolatedTagCrowdDepthTest
