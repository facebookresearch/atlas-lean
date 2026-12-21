/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.UnequalAddressPairCalibration
import Mathlib.Tactic

/-! # Calibration from retained unequal address pairs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2–3.5.3, hash addresses and collisions, pp. 64–67. Vadhan treats finite address distributions and collisions. The inverse from the collision-rejected joint table is proved here. -/

open MathlibExt.Combinatorics.UnequalAddressPairCalibration
namespace UnequalAddressPairCalibrationTest
-- After filtering ties, each direction has probability one half, not three sixteenths.
example : table (fun i : Bool ↦ if i then 1/4 else 3/4) false true=1/2 := by
  norm_num [table,Fintype.sum_bool]
end UnequalAddressPairCalibrationTest
