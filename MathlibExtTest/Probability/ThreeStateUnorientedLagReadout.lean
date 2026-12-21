/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ThreeStateUnorientedLagReadout
import Mathlib.Tactic

/-! # Three-state reconstruction from unoriented walk observations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite transition matrices, pp. 35–37. Vadhan describes walk transitions and matrix powers. The inverse from unoriented flows and a single return statistic is proved here. -/

open MathlibExt.Probability.ThreeStateUnorientedLagReadout
namespace ThreeStateUnorientedLagReadoutTest
-- A stationary identity chain has joint two-step return mass equal to its mass at zero.
example : back (fun _ ↦ 1/3) (fun i j ↦ if i=j then 1/3 else 0)=1/3 := by
  norm_num [back,Fin.sum_univ_three]
end ThreeStateUnorientedLagReadoutTest
