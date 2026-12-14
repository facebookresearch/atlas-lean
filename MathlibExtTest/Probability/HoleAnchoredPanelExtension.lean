/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.HoleAnchoredPanelExtension
import Mathlib.Tactic

/-! # Unique longer exchangeable panels from an absent count

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.4, Definition 3.29, p. 71. Vadhan models sampling with finite random seeds. The anchored reconstruction of longer exchangeable row laws is derived here. -/

namespace HoleAnchoredPanelExtensionTest
open MathlibExt.Probability.HoleAnchoredPanelExtension

-- Symmetric per-word weights 2,1,0,1,2 (before normalization) allow two extra draws,
-- but the third continuation requires a genuinely negative end weight.
private def row : ℕ → ℝ
  | 0 | 4 => 2
  | 1 | 3 => 1
  | _ => 0

example : continuation 2 row 2 0 = 0 ∧ continuation 2 row 2 1 = 1 ∧
    continuation 2 row 3 0 = -1 := by
  let a : ℝ := 2-(1-0)
  let b : ℝ := 1-0
  change a-(b-0)=0 ∧ b-0=1 ∧ (a-(b-0))-((b-0)-0) = -1
  norm_num [a,b]

end HoleAnchoredPanelExtensionTest
