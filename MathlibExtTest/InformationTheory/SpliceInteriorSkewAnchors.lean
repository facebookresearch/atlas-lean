/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SpliceInteriorSkewAnchors
import Mathlib.Tactic

/-! # Centered records of a random word boundary

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133. Vadhan compares words coordinatewise. The random splice boundary and signed mixed-moment inverse are derived here. -/

namespace SpliceInteriorSkewAnchorsTest
open MathlibExt.InformationTheory.SpliceInteriorSkewAnchors

example : records (1/4) (1/3) (1/2) (-2) 3 4=(-1,-1) := by norm_num [records]

end SpliceInteriorSkewAnchorsTest
