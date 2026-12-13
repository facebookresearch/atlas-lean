/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PoleVisibleBucketParity
import Mathlib.Tactic

/-! # Parity sweeps of a hash bucket

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static bucket hashing, p. 67. Vadhan describes static bucket collisions. The independent resident arrivals, parity detector and full odds-multiplicity inverse are derived here. -/

namespace PoleVisibleBucketParityTest
open MathlibExt.Combinatorics.PoleVisibleBucketParity

example : scan ({1,1,2} : Multiset ℝ) 3 2 1=3 := by norm_num [scan]

end PoleVisibleBucketParityTest
