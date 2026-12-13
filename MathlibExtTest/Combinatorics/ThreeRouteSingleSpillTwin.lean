/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ThreeRouteSingleSpillTwin
import Mathlib.Tactic

/-! # Single-diversion spill patterns in a three-key ring

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static bucket hashing, p. 67. Vadhan describes static hash buckets. The three-route single-diversion detector and its coupled odds-scale twin are derived here. -/

namespace ThreeRouteSingleSpillTwinTest
open MathlibExt.Combinatorics.ThreeRouteSingleSpillTwin

example : spill 1 2 3 = (1/24,1/12,1/8) := by norm_num [spill]

end ThreeRouteSingleSpillTwinTest
