/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OrientedRunBoundaryAliases
import Mathlib.Tactic

/-! # Run entrances and exits on a ring of independent bits

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, independent trials, pp. 24–25; §5.1, indexed words, pp. 132–134. Vadhan uses independent sampling and binary words. The inverse from oriented local boundaries and its parity obstruction are proved here. -/

open MathlibExt.Probability.OrientedRunBoundaryAliases
example : edge (1/4) (1/2) = (3/8,1/8) := by norm_num [edge]
