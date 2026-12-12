/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.DescendantClosedTestOptimum
import Mathlib.Tactic

/-! # Descendant-closed distinguishing events

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.1.1, Definition 7.1, p. 214; §6.1.1, Definition 6.2, p. 169. Vadhan defines advantage for restricted tests. The rooted-tree restriction and its optimization are proved here. -/

open MathlibExt.Combinatorics.DescendantClosedTestOptimum
namespace DescendantClosedTestOptimumTest
-- Accept the positive child but not its negative parent.
example : (values (.branch (-7) (.branch 3 .nil .nil) (.branch (-2) .nil .nil))).2=3 := by
  norm_num [values]
end DescendantClosedTestOptimumTest
