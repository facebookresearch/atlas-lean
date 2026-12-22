/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ConflictTagEfficiencyInverse
import Mathlib.Tactic

/-! # Two censored tag histograms for collision calibration

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, hash collisions in a directory, pp. 66–67. Vadhan compares pairs of hash addresses for equality. The two occupancy levels, heterogeneous reporting and reconstruction are proved here. -/

namespace ConflictTagEfficiencyInverseTest
open MathlibExt.Combinatorics.ConflictTagEfficiencyInverse
example : raw (1/2) (1/3) 2 = 1/8 := by norm_num [raw]
end ConflictTagEfficiencyInverseTest
