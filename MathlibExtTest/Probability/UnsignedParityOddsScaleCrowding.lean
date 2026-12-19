/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.UnsignedParityOddsScaleCrowding
import Mathlib.Tactic

/-! # Many odds scales from one unsigned parity reading

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, independent repetitions, pp. 22–23. Vadhan considers independent randomized trials. We record the absolute even-minus-odd bias of a heterogeneous activation panel. -/

namespace UnsignedParityOddsScaleCrowdingTest
open MathlibExt.Probability.UnsignedParityOddsScaleCrowding

example : let a := fun b : Bool ↦ if b then (4:ℝ) else 1
    bias a 2 = 1/9 ∧ bias a 1 = 0 := by norm_num [bias, Fintype.prod_bool]

end UnsignedParityOddsScaleCrowdingTest
