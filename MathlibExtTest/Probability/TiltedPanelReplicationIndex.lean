/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.TiltedPanelReplicationIndex
import Mathlib.Tactic

/-! # Integral replication fits for a blended mean and variance detector

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, Theorem 2.21, p. 22. Vadhan studies sums of independent observations. The blind gain and replication criterion for the tilt instrument is derived here. -/

namespace TiltedPanelReplicationIndexTest
open MathlibExt.Probability.TiltedPanelReplicationIndex Finset

-- Replicating a panel three times is invisible when both gains are divided by three.
example (z : ℝ) : survey {1,3} (fun s ↦ if s=1 then 2 else 3) 6 9 4 z =
    survey {1,3} (fun s ↦ if s=1 then 6 else 9) 2 3 4 z := by
  norm_num [survey,sum_insert]; ring

end TiltedPanelReplicationIndexTest
