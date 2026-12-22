/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SaturatingCounterAudit
import Mathlib.Tactic

/-! # A disjoint-population ambiguity test for a saturating counter

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definition 6.2, p. 169. Vadhan defines statistical difference using event tests. The summability and mean-audit criterion for the saturating undercount is local. -/

namespace SaturatingCounterAuditTest
open MathlibExt.Probability.SaturatingCounterAudit

-- Retain one third. Giving count two twice the audit weight of count one cancels
-- their opposite invisible perturbations; a separate audit of zero does not cancel.
example :
    let d := profile (fun _ ↦ (1:ℝ)/3)
    d 1 + 2*d 2 = 0 ∧ d 0 = 1 ∧ d 3 = -3/8 := by norm_num [profile]

end SaturatingCounterAuditTest
