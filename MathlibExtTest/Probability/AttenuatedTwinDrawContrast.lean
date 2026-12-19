/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AttenuatedTwinDrawContrast
import Mathlib.Tactic

/-! # Source midpoint under an attenuated two-draw contrast

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, independent samples, pp. 24–25; §6.1.1, statistical difference, p. 169. Vadhan compares event masses and draws independent samples. The signed two-draw measurement, midpoint inverse and gain region are derived here. -/

namespace AttenuatedTwinDrawContrastTest
open MathlibExt.Probability.AttenuatedTwinDrawContrast
example : table (fun _ : Bool ↦ 1/2) (fun i ↦ if i then 3/4 else 1/4) (1/2) false true =
    1/32 := by norm_num [table]

-- The same nonzero contrast is compatible with two different gains and source pairs.
example : let laws := fun (a : ℝ) (b : Bool) ↦ if b then a else 1-a
    table (laws (3/4)) (laws (1/4)) (1/2)=table (laws (5/8)) (laws (3/8)) 1 := by
  intro laws; funext i j; cases i <;> cases j <;> norm_num [table,laws]
end AttenuatedTwinDrawContrastTest
