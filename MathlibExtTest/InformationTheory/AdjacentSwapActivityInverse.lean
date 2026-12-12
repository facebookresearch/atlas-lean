/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.AdjacentSwapActivityInverse
import Mathlib.Tactic

/-! # Inverse activities for a disjoint adjacent-swap channel

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, finite words and corruption models, pp. 132–134. Vadhan considers corruption of words. The hard-exclusion swap channel and recovery from edge marginals are derived here. -/

namespace AdjacentSwapActivityInverseTest
open MathlibExt.InformationTheory.AdjacentSwapActivityInverse
example : partition [2,3,5]=21 := by norm_num [splitFirst.2,splitFirst.1]
end AdjacentSwapActivityInverseTest
