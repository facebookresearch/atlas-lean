/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.FourBucketTollContinuum
import Mathlib.Tactic

/-! # Four ordered bucket loads with hidden tolls

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static bucket hashing, p. 67. Vadhan considers static bucket addresses. The one-parameter family of four-bucket fits with label-dependent charges is derived here. -/

namespace FourBucketTollContinuumTest
open MathlibExt.Combinatorics.FourBucketTollContinuum

example : six 1 2 3 0 0 0 0 = six 3 2 1 6 (-6) (-6) (-6) := by norm_num [six]

end FourBucketTollContinuumTest
