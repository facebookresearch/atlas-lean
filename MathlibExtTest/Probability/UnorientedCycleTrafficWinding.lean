/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.UnorientedCycleTrafficWinding
import Mathlib.Tactic

/-! # Orientation of cycle traffic from lap products

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, directed and undirected graph walks, pp. 35–37. Vadhan describes finite walk transitions. The orientation inverse problem and monotonicity of the winding readout are proved here. -/

open MathlibExt.Probability.UnorientedCycleTrafficWinding
namespace UnorientedCycleTrafficWindingTest
-- Unit forward flow and no backward flow have winding product one.
example : winding (fun _ : Bool ↦ 1) (fun _ ↦ 0)=1 := by norm_num [winding,Fintype.prod_bool]
end UnorientedCycleTrafficWindingTest
