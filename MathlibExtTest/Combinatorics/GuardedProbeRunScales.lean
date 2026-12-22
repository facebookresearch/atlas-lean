/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.GuardedProbeRunScales
import Mathlib.Tactic

/-! # Recovering weighted probe runs from guard insertions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static dictionary lookup, pp. 66–67. Vadhan discusses static bucket lookup. The stopping-guard interventions and reconstruction of start and residual cost profiles are derived here. -/

namespace GuardedProbeRunScalesTest
open MathlibExt.Combinatorics.GuardedProbeRunScales
example : saved (fun i : ℕ ↦ (i:ℝ)+1) (fun i ↦ 5-i) 0 [0,2]=11 := by norm_num [saved]
end GuardedProbeRunScalesTest
