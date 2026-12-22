/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DestinationRedrawStationarityWindow
import Mathlib.Tactic

/-! # Restoring a stationary law by destination-dependent redraws

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk matrices, pp. 35–37. Vadhan uses finite transition matrices to study walks. The destination redraw rule and its feasible rejection budgets are proved here. -/

open MathlibExt.Probability.DestinationRedrawStationarityWindow
namespace DestinationRedrawStationarityWindowTest
example : output (fun _ : Unit ↦ 1) (fun _ ↦ 1) (fun _ ↦ (1/3:ℝ)) ()=1 := by norm_num [output]
end DestinationRedrawStationarityWindowTest
