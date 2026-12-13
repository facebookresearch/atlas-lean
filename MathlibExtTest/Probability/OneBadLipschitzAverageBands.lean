/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OneBadLipschitzAverageBands
import Mathlib.Tactic

/-! # Mean ambiguity after one faulty Lipschitz reading

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23, p. 24. Vadhan asks for additive oracle-mean estimation. The metric score restriction, adversarial bad reading and exact ambiguity bands are derived here. -/

namespace OneBadLipschitzAverageBandsTest
open MathlibExt.Probability.OneBadLipschitzAverageBands

example : fits (fun i j : Bool ↦ if i=j then 0 else 1) (fun _ ↦ 1) {true} (fun _ ↦ 1) := by
  refine ⟨by intro; norm_num,?_,by simp⟩; intro i j; cases i <;> cases j <;> norm_num

end OneBadLipschitzAverageBandsTest
