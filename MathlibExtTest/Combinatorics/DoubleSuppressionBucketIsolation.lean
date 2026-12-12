/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.DoubleSuppressionBucketIsolation
import Mathlib.Tactic

/-! # Single-key isolation with two suppression intensities

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static dictionary collisions, pp. 66–67. Vadhan requires injective addresses for a perfect dictionary. The independent activation and suppression experiment and reconstruction are proved here. -/

namespace DoubleSuppressionBucketIsolationTest
open MathlibExt.Combinatorics.DoubleSuppressionBucketIsolation
example : sole (fun _ : Bool ↦ ()) (fun _ ↦ 1/2) (fun _ ↦ 1/2) true = 1/8 := by
  norm_num [sole,Fintype.univ_bool]
end DoubleSuppressionBucketIsolationTest
