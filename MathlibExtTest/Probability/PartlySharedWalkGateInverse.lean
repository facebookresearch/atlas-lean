/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PartlySharedWalkGateInverse
import Mathlib.Tactic

/-! # Inferring a partially shared clock from replicated moves

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walk transitions and loops, pp. 35–37; §2.2.3, independent repetitions, pp. 22–23. Vadhan discusses walk transitions and independent trials. The common-versus-private gate measurement and reconstruction are proved here. -/

open MathlibExt.Probability.PartlySharedWalkGateInverse
namespace PartlySharedWalkGateInverseTest
example : allMove (1/2) (1/2) 1 2=3/8 := by norm_num [allMove]
end PartlySharedWalkGateInverseTest
