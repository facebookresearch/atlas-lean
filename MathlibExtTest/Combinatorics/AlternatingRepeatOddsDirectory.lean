/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.AlternatingRepeatOddsDirectory
import Mathlib.Tactic

/-! # Alternating-arity directory repeat odds

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static bucket hashing, p. 67. Vadhan discusses static address collisions. The alternating repeat design with label-dependent retention and its single load constraint are derived here. -/

namespace AlternatingRepeatOddsDirectoryTest
open MathlibExt.Combinatorics.AlternatingRepeatOddsDirectory

example : readout (fun _ ↦ 2) (fun _ ↦ 3) (fun _ ↦ 1) (fun _ ↦ 0) 0 = (0,1) := by
  norm_num [readout]

end AlternatingRepeatOddsDirectoryTest
