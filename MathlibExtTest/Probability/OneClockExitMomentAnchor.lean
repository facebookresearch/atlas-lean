/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OneClockExitMomentAnchor
import Mathlib.Tactic

/-! # Recovering a tick from an anchored passage moment

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk transition probabilities, p. 36. Vadhan describes finite walk transitions. This inverse for a held interval with an unknown physical time unit is derived here. -/

namespace OneClockExitMomentAnchorTest
open MathlibExt.Probability.OneClockExitMomentAnchor

example : fits 1 (fun _ ↦ 1/4) (fun _ ↦ 1/4) 1
    (fun i ↦ i/2) (fun i ↦ if i=1 then 2 else 0) (fun i ↦ if i=1 then 6 else 0) := by
  intro i h; interval_cases i; norm_num [dropAt]

end OneClockExitMomentAnchorTest
