/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.UnsignedSamplerRectangleComponents
import Mathlib.Tactic

/-! # Unsigned crossed-pair differences for sampling tables

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23, p. 24. Vadhan estimates finite oracle averages. These squared differences between two pairings and the graph-dependent ambiguity are derived here. -/

namespace UnsignedSamplerRectangleComponentsTest
open MathlibExt.Probability.UnsignedSamplerRectangleComponents

example : rect (fun x y : ℝ ↦ x*y+x+2*y) 1 3 2 5=36 := by norm_num [rect]

end UnsignedSamplerRectangleComponentsTest
