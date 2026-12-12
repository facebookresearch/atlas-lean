/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SingletonProbeInteractionAtlas
import Mathlib.Tactic

/-! # Mixed insertion effects on singleton bucket counts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static bucket hashing, p. 67. Vadhan discusses collisions among bucket addresses. The weighted singleton experiment and its two-setting criterion are derived here. -/

namespace SingletonProbeInteractionAtlasTest
open MathlibExt.Combinatorics.SingletonProbeInteractionAtlas

example : score (fun _ : Unit ↦ 2) (fun _ ↦ 1) () () 1 1 (1/2) = 1/4 := by
  norm_num [score]

end SingletonProbeInteractionAtlasTest
