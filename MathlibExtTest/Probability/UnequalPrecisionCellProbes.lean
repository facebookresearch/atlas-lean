/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.UnequalPrecisionCellProbes
import Mathlib.Tactic

/-! # Two-cell mean probes with unequal precision

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23, p. 24. Vadhan formulates oracle mean estimation. The continuous cell geometry, unequal oracle errors and the optimal allocation are derived here. -/

namespace UnequalPrecisionCellProbesTest
open MathlibExt.Probability.UnequalPrecisionCellProbes

example : envelope 0 (1/4) (3/4) (3/8) (7/8)=7/32 := by norm_num [envelope]

end UnequalPrecisionCellProbesTest
