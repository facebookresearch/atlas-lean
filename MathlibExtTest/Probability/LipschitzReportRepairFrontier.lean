/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LipschitzReportRepairFrontier
import Mathlib.Tactic

/-! # Repairing incompatible finite measurements of a Lipschitz oracle

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, real-valued oracle sampling, pp. 24–25. Vadhan samples numerical values of an oracle. The Lipschitz promise, discard budget, conflict graph and sharp repair tradeoff are proved here. -/

open MathlibExt.Probability.LipschitzReportRepairFrontier
namespace LipschitzReportRepairFrontierTest
-- On one site no correction is needed, even for a nonzero measured value.
example : radius (fun _ : Unit ↦ (0:ℝ)) (fun _ ↦ 3) {()}=0 := by simp [radius]
end LipschitzReportRepairFrontierTest
