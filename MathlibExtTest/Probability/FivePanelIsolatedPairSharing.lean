/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FivePanelIsolatedPairSharing
import Mathlib.Tactic

/-! # Partially coupled five-report panels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, independent repetitions, pp. 22–23. Vadhan studies accuracy under independent repetition. A hidden source of dependence affecting one random pair or the entire panel is modeled here. -/

namespace FivePanelIsolatedPairSharingTest
open MathlibExt.Probability.FivePanelIsolatedPairSharing

example : panel (1/4) (1/4) (1/4) (1/8) = panel (1/2) (1/2) (1/64) (1/2) := by
  norm_num [panel]

end FivePanelIsolatedPairSharingTest
