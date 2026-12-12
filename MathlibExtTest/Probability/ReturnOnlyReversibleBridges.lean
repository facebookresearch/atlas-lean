/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ReturnOnlyReversibleBridges
import Mathlib.Tactic

/-! # Reversible kernels from return-only middle sites

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk transitions, pp. 35–37; §4.3.2, squaring walks, pp. 105–106. Vadhan composes ordinary walk transitions. The sufficiency of return-only conditional midpoint data under reversibility is proved here. -/

namespace ReturnOnlyReversibleBridgesTest
open MathlibExt.Probability.ReturnOnlyReversibleBridges
example : bridge (fun i j : Bool ↦ if i=j then 3/4 else 1/4) true false=1/10 := by
  norm_num [bridge,Fintype.sum_bool]
end ReturnOnlyReversibleBridgesTest
