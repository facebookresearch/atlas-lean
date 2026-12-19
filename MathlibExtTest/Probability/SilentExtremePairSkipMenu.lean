/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SilentExtremePairSkipMenu
import Mathlib.Tactic

/-! # Sparse extreme-pair calibration without singleton frequencies

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, p. 67. Vadhan discusses lookup at named addresses. The model here records two distinct extreme successful positions and discards empty and singleton scans. -/

namespace SilentExtremePairSkipMenuTest
open MathlibExt.Probability.SilentExtremePairSkipMenu

example : fits 1 {0} ∅ (fun _ ↦ 1) (fun _ ↦ 1) 1
    (fun _ ↦ 1/2) (fun _ ↦ 1/3) 6 := by norm_num [fits]

end SilentExtremePairSkipMenuTest
