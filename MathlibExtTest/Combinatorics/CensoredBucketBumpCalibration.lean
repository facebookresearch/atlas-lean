/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CensoredBucketBumpCalibration
import Mathlib.Tactic

/-! # Repeated directory increments with censored loads

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static bucket hashing, p. 67. Vadhan uses addresses in a static directory. The repeated load-increment experiment and its saturation ambiguity are derived here. -/

namespace CensoredBucketBumpCalibrationTest
open MathlibExt.Combinatorics.CensoredBucketBumpCalibration

example : delta 2 (1/2) (fun i ↦ if i=1 then 8 else 0) 3 = 4 ∧
    delta 2 (1/2) (fun i ↦ if i=1 then 8 else 0) 1 = -4 := by norm_num [delta]

end CensoredBucketBumpCalibrationTest
