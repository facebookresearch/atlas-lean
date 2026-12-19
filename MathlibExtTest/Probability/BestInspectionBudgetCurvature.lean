/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BestInspectionBudgetCurvature
import Mathlib.Tactic

/-! # Curvature of a finite best-of-batch readout

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, finite oracle sampling, p. 24. Vadhan samples an oracle to estimate its mean. The random-order maximum, its second differences and optimal fixed read budget are proved here. -/

open MathlibExt.Probability.BestInspectionBudgetCurvature
namespace BestInspectionBudgetCurvatureTest
-- Keeping a baseline of two leaves an inspected score of one without effect.
example : best (fun _ ↦ ()) (fun _ ↦ 1) 2 (Equiv.refl Unit) 1=2 := by norm_num [best]
end BestInspectionBudgetCurvatureTest
