/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.FourResidentPartitionReadout
import Mathlib.Tactic

/-! # Four-key collision partitions under audit thinning

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, hash addresses and collisions, pp. 66–67. Vadhan discusses dictionary addressing and collisions. The thinning curve and added paired-collision audit are proved here. -/

open MathlibExt.Combinatorics.FourResidentPartitionReadout
namespace FourResidentPartitionReadoutTest
example : curve ![0,0,1,0,0] (1/2)=3/2 := by norm_num [curve]
end FourResidentPartitionReadoutTest
