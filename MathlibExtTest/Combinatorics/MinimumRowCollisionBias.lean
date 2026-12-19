/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.MinimumRowCollisionBias
import Mathlib.Tactic

/-! # Bias of the minimum of independent hash rows

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2–3.5.3, Definition 3.21 and static dictionaries, pp. 64, 66–67; §3.6, Problem 3.6, pp. 75–76. Vadhan discusses static hash collisions and asks about frequency sketches. The minimum-counter statistic and its exact bias are proved here. -/

open MathlibExt.Combinatorics.MinimumRowCollisionBias
namespace MinimumRowCollisionBiasTest
-- A fair hash row has excess 2 or 0. Two independent rows have mean minimum excess 1/2.
example : bias (fun _ : Bool ↦ 1/2) (fun b ↦ if b then 2 else 0) 2 2=1/2 := by
  norm_num [bias,Fintype.sum_bool]
end MinimumRowCollisionBiasTest
