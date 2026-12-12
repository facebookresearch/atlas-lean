/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.HiddenHubPairCutContrasts
import Mathlib.Tactic

/-! # Two-leaf cut probes with one unprobed hub

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.4, Definition 2.37, p. 31. Vadhan defines the cut size of a graph. The partial weighted-cut observations, hub meter and exceptional four-leaf cancellation are derived here. -/

namespace HiddenHubPairCutContrastsTest
open MathlibExt.Combinatorics.HiddenHubPairCutContrasts

example : cut (fun _ : Bool ↦ 5) (fun i j ↦ if i=j then 0 else 2) false true=6 := by norm_num [cut]

end HiddenHubPairCutContrastsTest
