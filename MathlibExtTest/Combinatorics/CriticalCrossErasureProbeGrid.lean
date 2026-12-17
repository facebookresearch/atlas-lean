/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CriticalCrossErasureProbeGrid
import Mathlib.Tactic

/-! # Critical layouts for a cross-shaped erasure

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133. Vadhan measures word disagreement across coordinates. This two-axis coordinate erasure model and the extremal layout classification are derived here. -/

namespace CriticalCrossErasureProbeGridTest
open MathlibExt.Combinatorics.CriticalCrossErasureProbeGrid

example : loss (fun i j : Bool ↦ if i=j then 1 else 0) false true = 2 := by
  norm_num [loss,Fintype.sum_bool]

end CriticalCrossErasureProbeGridTest
