/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LacunarySignedModeWeights
import Mathlib.Tactic

/-! # Lacunary lag panels for a signed spectrum

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.3, Theorem 2.54, p. 39. Vadhan describes symmetric walk modes. The separate radius and orientation inventory from even and odd observations is derived here. -/

namespace LacunarySignedModeWeightsTest
open MathlibExt.Probability.LacunarySignedModeWeights

example : lag {(1/2:ℝ)} (fun _ ↦ 3) (fun _ ↦ 1) 1=(1,1/4) := by norm_num [lag]

end LacunarySignedModeWeightsTest
