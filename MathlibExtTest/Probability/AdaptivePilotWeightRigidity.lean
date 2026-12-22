/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AdaptivePilotWeightRigidity
import Mathlib.Tactic

/-! # Pilot weight rigidity under outcome-dependent sample size

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, oracle average and independent samples, pp. 24–25; §3.5.4, variance of an average, pp. 68–69. Vadhan averages independent oracle scores and computes sampling variances. The adaptive allocation rule, universal unbiasedness criterion and optimal retained pilot weight are proved here. -/

open MathlibExt.Probability.AdaptivePilotWeightRigidity
namespace AdaptivePilotWeightRigidityTest
-- A quarter of the pilot score and three quarters of the fresh mean.
example : blend (fun _ : Bool ↦ 1/4) (fun _ ↦ 8) 4 true = 5 := by norm_num [blend]
end AdaptivePilotWeightRigidityTest
