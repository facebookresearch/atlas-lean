/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.StationaryDestinationAcceptanceInverse
import Mathlib.Tactic

/-! # Stationary inversion of destination-selective observations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite-state walks and transitions, pp. 35–37. Vadhan describes transition matrices of finite walks. The destination censoring and the stationary identification result are proved here. -/

open MathlibExt.Probability.StationaryDestinationAcceptanceInverse
namespace StationaryDestinationAcceptanceInverseTest
example : undo (fun _ _ : Bool ↦ (1/2:ℝ)) (fun j ↦ if j then 2 else 1) false true=2/3 := by
  norm_num [undo,Fintype.sum_bool]
end StationaryDestinationAcceptanceInverseTest
