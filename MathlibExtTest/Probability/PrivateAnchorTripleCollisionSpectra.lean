/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PrivateAnchorTripleCollisionSpectra
import Mathlib.Tactic

/-! # Private calibration of an anchored collision channel

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2, independent collision comparisons, p. 180. Vadhan counts collisions between independent samples. A third, anchored query is read with its own gain and conditional pedestal in this observation model. -/

namespace PrivateAnchorTripleCollisionSpectraTest
open MathlibExt.Probability.PrivateAnchorTripleCollisionSpectra Matrix

example : (tables (1 : Matrix Bool Bool ℝ) false 3 2).2 true true=2 ∧
    (tables (1 : Matrix Bool Bool ℝ) false 3 2).2 false false=5 := by
  norm_num [tables,Matrix.one_apply]

end PrivateAnchorTripleCollisionSpectraTest
