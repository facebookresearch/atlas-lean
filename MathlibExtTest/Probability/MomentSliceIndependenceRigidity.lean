/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MomentSliceIndependenceRigidity
import Mathlib.Tactic

/-! # Independence under latent mixing with a pinned mean

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, Theorem 2.21, p. 22. Vadhan discusses independence of repeated readings. The criterion for all hidden laws at one mean is local. -/

namespace MomentSliceIndependenceRigidityTest
open MathlibExt.Probability.MomentSliceIndependenceRigidity

example : pool ![(1/4 : ℝ),1/2,1/4] ![(-1:ℝ),0,1] = 0 := by
  norm_num [pool,dotProduct,Fin.sum_univ_succ]

end MomentSliceIndependenceRigidityTest
