/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ProductOracleLoadPriceSaddle
import Mathlib.Tactic

/-! # A product of oracle estimates under a pooled variance budget

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23, p. 24. Vadhan estimates one bounded oracle average. The multiple-factor variance game and its sampling prices are imposed here. -/

namespace ProductOracleLoadPriceSaddleTest
open MathlibExt.Probability.ProductOracleLoadPriceSaddle

example : bill (fun _ : Unit ↦ 6) (fun _ ↦ 2) = Real.log 4 := by
  norm_num [bill]

end ProductOracleLoadPriceSaddleTest
