/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SingleDeletionCoordinateMarginals
import Mathlib.Tactic

/-! # Coordinate marginals of a one-deletion channel

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, finite words and corruption, pp. 132–134. Vadhan measures the fraction of coordinates where words disagree. The random deletion model and its marginal-only inverse are proved here. -/

namespace SingleDeletionCoordinateMarginalsTest
open MathlibExt.InformationTheory.SingleDeletionCoordinateMarginals
example : marginal (fun i ↦ decide (i=1)) (fun _ ↦ 2/3) 0=2/3 ∧
    marginal (fun i ↦ decide (i=1)) (fun _ ↦ 2/3) 1=1/3 := by norm_num [marginal]
end SingleDeletionCoordinateMarginalsTest
