/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ThreeBankMajorityGainRigidity
import Mathlib.Tactic

/-! # Calibrating three banks from majority outputs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, independent repetition and voting, pp. 22–23. Vadhan discusses majority decisions after independent repetitions. The heterogeneous banks and common affine calibration inverse are derived here. -/

namespace ThreeBankMajorityGainRigidityTest
open MathlibExt.Probability.ThreeBankMajorityGainRigidity

example : panel (1/4) (1/2) (1/2) (-1/2) 1=7/8 := by norm_num [panel]

end ThreeBankMajorityGainRigidityTest
