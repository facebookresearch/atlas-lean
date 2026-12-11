/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.StationaryFlowReturnBottleneck
import Mathlib.Tactic

/-! # Return bottlenecks in stationary flows

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, transition rows and stationary laws, pp. 35–37; §4.1.3, edge boundaries, pp. 88–89. Vadhan describes stationary walks and edge expansion. This quantitative directed return-path certificate is derived from circulation balance, not a spectral expansion hypothesis. -/

open MathlibExt.Probability.StationaryFlowReturnBottleneck Finset
namespace StationaryFlowReturnBottleneckTest
-- A three-cycle has only one positive route back from 1 to 0; it goes through 2.
-- Each positive edge has mass one, so the return bottleneck can be one here.
private def F (i j : Fin 3) : ℝ := if j=i+1 then 1 else 0
example : Relation.ReflTransGen (fun i j ↦ 1 ≤ F i j) 1 0 := by
  apply Relation.ReflTransGen.tail (b := (2 : Fin 3))
  · exact Relation.ReflTransGen.single (by norm_num [F])
  · norm_num [F]
end StationaryFlowReturnBottleneckTest
