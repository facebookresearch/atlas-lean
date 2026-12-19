/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.TwoEventVariationRepair
import Mathlib.Tactic

/-! # Variation repair under two overlapping marginal constraints

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, statistical difference, p. 169. Vadhan gives the half-norm rule for variation. The two-event repair interval and its exact excess cost are proved here. -/

open MathlibExt.Probability.TwoEventVariationRepair
namespace TwoEventVariationRepairTest
example : loss (1/4) (1/4) (1/4) (1/4) (1/2) (1/2) (1/8)=1/2 := by norm_num [loss]
end TwoEventVariationRepairTest
