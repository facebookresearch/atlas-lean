/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OrderedTwoStateKernelSchedule
import Mathlib.Tactic

/-! # Optimal ordering of two-state walk steps

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, transition matrices for finite walks, pp. 35–37. Vadhan describes finite walk transitions. The heterogeneous two-state scheduling rule and its exact exchange gain are proved here. -/

open MathlibExt.Probability.OrderedTwoStateKernelSchedule
namespace OrderedTwoStateKernelScheduleTest
-- A complete refresh keeps only the final target.
example : run (fun _ : Bool ↦ 0) (fun b ↦ if b then 1 else 0) [false,true] 0=1 := by
  norm_num [run]
end OrderedTwoStateKernelScheduleTest
