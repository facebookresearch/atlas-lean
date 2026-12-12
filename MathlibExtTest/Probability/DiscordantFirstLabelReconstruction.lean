/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DiscordantFirstLabelReconstruction
import Mathlib.Tactic

/-! # First-only readout of a discordant sample pair

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, independent oracle samples, p. 24; §6.2.1, matching or differing independent copies, pp. 179–180. Vadhan studies independent draws and their collision probability. The label-only readout with a public rejection and its complete ambiguity classification are proved here. -/

open MathlibExt.Probability.DiscordantFirstLabelReconstruction
namespace DiscordantFirstLabelReconstructionTest
-- Two complementary binary source laws yield the same two public successes.
example (i : Bool) : report (fun j : Bool ↦ if j then 1/4 else 3/4) i = 3/16 := by
  cases i <;> norm_num [report]
end DiscordantFirstLabelReconstructionTest
