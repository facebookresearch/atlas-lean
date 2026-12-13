/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.DistinctSupportCollisionEnvelope
import Mathlib.Tactic

/-! # Distinct outputs of a sampler at fixed pair collisions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.4, Definition 3.29, p. 71; §6.2, p. 180. Vadhan describes sampled output positions and collision probability. This frontier concerns finite mixtures of integer occupancy profiles at a prescribed average collision count. -/

namespace DistinctSupportCollisionEnvelopeTest
open MathlibExt.Combinatorics.DistinctSupportCollisionEnvelope

example : pairs [3,2,2] = 10 ∧ pairs [4,3] = 18 := by norm_num [pairs]

end DistinctSupportCollisionEnvelopeTest
