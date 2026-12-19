/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.StratifiedRetentionCapProfile
import Mathlib.Tactic

/-! # Flattening a source under fixed stratum retention

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.2, collision probability and capped atoms, pp. 171–173; §6.4, Problem 6.7, conditional sources, p. 206. Vadhan defines entropy measures and uses bounds on atom masses. The stratum retention constraints and optimal excess-mass profile are proved here. -/

open MathlibExt.Probability.StratifiedRetentionCapProfile
namespace StratifiedRetentionCapProfileTest
-- Equal masses have no excess at their own threshold.
example : excess (fun _ _ : Bool ↦ (1/4:ℝ)) (1/4)=0 := by simp [excess]
end StratifiedRetentionCapProfileTest
