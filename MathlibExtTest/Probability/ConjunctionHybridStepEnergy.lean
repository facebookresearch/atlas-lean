/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ConjunctionHybridStepEnergy
import Mathlib.Tactic

/-! # Squared acceptance steps along product hybrids

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.3, product hybrid distributions, pp. 225–226; §2.3.1, independent trials, pp. 24–25. Vadhan telescopes acceptance differences over hybrids. The optimal order for squared steps of a conjunction is proved here. -/

namespace ConjunctionHybridStepEnergyTest
open MathlibExt.Probability.ConjunctionHybridStepEnergy
example : energy [1/4,1/2]=13/64 ∧ energy [1/2,1/4]=17/64 := by norm_num [energy]
end ConjunctionHybridStepEnergyTest
