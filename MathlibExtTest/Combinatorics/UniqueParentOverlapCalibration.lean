/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.UniqueParentOverlapCalibration
import Mathlib.Tactic

/-! # Unique-parent labels under shared and independent thinning

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.5, Problem 4.10, unique neighbors, p. 126; §2.3.1, independent sampling, pp. 24–25. Vadhan asks about unique neighbors. The conditional comparisons, one-private-parent intervention and boundary ambiguity are proved here. -/

namespace UniqueParentOverlapCalibrationTest
open MathlibExt.Combinatorics.UniqueParentOverlapCalibration
example : readings 4 3 2 1 = (1/6,1/2,2/15) := by norm_num [readings]
end UniqueParentOverlapCalibrationTest
