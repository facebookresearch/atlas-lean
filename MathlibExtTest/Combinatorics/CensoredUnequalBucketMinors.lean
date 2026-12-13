/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CensoredUnequalBucketMinors
import Mathlib.Tactic

/-! # Collision mass behind an unequal-only table

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static hash collisions, p. 67. Vadhan considers collisions in assigning addresses. This conditional two-law experiment, the minor criterion and its ambiguity example are derived here. -/

namespace CensoredUnequalBucketMinorsTest
open MathlibExt.Combinatorics.CensoredUnequalBucketMinors

example : cell (fun i : Bool ↦ if i then 3/4 else 1/4) (fun _ ↦ 1/2) (1/2) false true=1/2 := by
  norm_num [cell]

end CensoredUnequalBucketMinorsTest
