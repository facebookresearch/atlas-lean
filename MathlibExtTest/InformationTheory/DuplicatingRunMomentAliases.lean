/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DuplicatingRunMomentAliases
import Mathlib.Tactic

/-! # Moment ambiguity of repeated symbols

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, corrupted words, p. 133. Vadhan considers corruption of finite words. The independent duplication channel and its moment-based ambiguity are derived here. -/

namespace DuplicatingRunMomentAliasesTest
open MathlibExt.InformationTheory.DuplicatingRunMomentAliases
example : mean (1/3) 9 = mean (1/2) 8 := by norm_num [mean]
end DuplicatingRunMomentAliasesTest
