/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MidpointSwapKernelReflection
import Mathlib.Tactic

/-! # Midpoint-swap contrasts of symmetric walks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walk transitions, pp. 35–37; §4.3, squaring a walk, pp. 105–106. Vadhan composes walk transitions. The swap intervention and its exact reflection ambiguity are proved here. -/

namespace MidpointSwapKernelReflectionTest
open MathlibExt.Probability.MidpointSwapKernelReflection
example : let P := fun i j : Bool ↦ if i=j then (3/4:ℝ) else 1/4
    let Q := fun i j : Bool ↦ if i=j then (1/4:ℝ) else 3/4
    loss P false=loss Q false ∧ P false false≠Q false false := by
  intro P Q; constructor
  · funext i j z; cases i <;> cases j <;> cases z <;> norm_num [loss,P,Q,Fintype.sum_bool]
  · norm_num [P,Q]
end MidpointSwapKernelReflectionTest
