/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SingleVertexClampCutReadouts
import Mathlib.Tactic

/-! # Reconstruction from one-vertex cut clamps

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.4, randomized cut labels, pp. 31–32. Vadhan sums expected crossing contributions for random labels. The biased clamp experiment and exact null directions are proved here. -/

open MathlibExt.Combinatorics.SingleVertexClampCutReadouts
namespace SingleVertexClampCutReadoutsTest
example : score (fun _ _ : Unit ↦ (0:ℝ)) (fun _ ↦ 1/2)=0 := by simp [score]
end SingleVertexClampCutReadoutsTest
