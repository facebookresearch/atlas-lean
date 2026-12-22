/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.FourArityMinorityBucketReads
import Mathlib.Tactic

/-! # Minority-bucket reports across sample sizes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static bucket hashing, p. 67. Vadhan considers collisions in static hashing. The role-blind rare-label detector and its three-versus-four arity identifiability threshold are derived here. -/

namespace FourArityMinorityBucketReadsTest
open MathlibExt.Combinatorics.FourArityMinorityBucketReads

example : (scan (2/5) (3/100) (49/100)).2.2.2 ≠ (scan (7/20) (7/400) (24/25)).2.2.2 := by
  norm_num [scan]

end FourArityMinorityBucketReadsTest
