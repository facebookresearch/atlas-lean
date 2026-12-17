/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.WitnessRaceOrderGapStability
import Mathlib.Tactic

/-! # Stability of first-witness credits under reprioritization

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.3, first satisfied clause, p. 30. Vadhan assigns a satisfying assignment to its first satisfied clause. The randomized priority model, quantitative cut bound and aggregate identifiability criterion are derived here. -/

namespace WitnessRaceOrderGapStabilityTest
open MathlibExt.Probability.WitnessRaceOrderGapStability

example : credit (fun _ : Unit ↦ 1) (fun _ (_ : Bool) ↦ 1/2)
    (fun i ↦ if i then 2 else 1) {true}=2/3 := by
  norm_num [credit,Fintype.sum_bool]

end WitnessRaceOrderGapStabilityTest
