/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.UnsignedPairSketchTotalJump
import Mathlib.Tactic

/-! # Invisible changes of total magnitude in pair sketches

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.6, pp. 75–76. Vadhan asks for a frequency second-moment estimate. The restricted reader here retains the squared signed sum of each named pair but discards the sign. -/

namespace UnsignedPairSketchTotalJumpTest
open MathlibExt.Probability.UnsignedPairSketchTotalJump

example : let x := fun i : Fin 6 ↦ if i=0 then (0:ℝ) else 1
    let y := fun i : Fin 6 ↦ if i=0 then (-2:ℝ) else 1
    energy x 0 1 = energy y 0 1 ∧ (∑ i,x i)^2 ≠ (∑ i,y i)^2 := by
  norm_num [energy, Fin.sum_univ_succ]

end UnsignedPairSketchTotalJumpTest
