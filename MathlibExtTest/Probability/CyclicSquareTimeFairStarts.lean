/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CyclicSquareTimeFairStarts
import Mathlib.Tactic

/-! # Second-moment fairness in a cyclic scan

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, p. 67. Vadhan studies locating a key. Here the order is circular and the randomization chooses only its starting position. -/

namespace CyclicSquareTimeFairStartsTest
open MathlibExt.Probability.CyclicSquareTimeFairStarts

example : let T := fun (s i : Bool) ↦ if s=i then (1/2:ℝ) else 1
    moments (fun _ ↦ 1/2) T false = (3/4,5/8) := by norm_num [moments,Fintype.sum_bool]

end CyclicSquareTimeFairStartsTest
