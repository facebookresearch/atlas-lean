/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FirstDetectionSandwichFibers
import Mathlib.Tactic

/-! # Time-resolved endpoint masses for arrival-dependent detection

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walk transitions, pp. 35–37; §4.2, restricting walks, pp. 96–97. Vadhan propagates finite walks and restricts paths. The arrival detector, two-bin sufficiency and odds criterion are proved here. -/

namespace FirstDetectionSandwichFibersTest
open MathlibExt.Probability.FirstDetectionSandwichFibers
example (A : Matrix Unit Unit ℝ) (a : A () () = 1 / 2) : bin A (fun _ ↦ 1) 1 () () = 1 / 4 := by
  unfold bin
  rw [pow_one,Matrix.mul_apply]
  simp only [Fintype.sum_unique,Matrix.mul_diagonal]
  rw [a]; norm_num
end FirstDetectionSandwichFibersTest
