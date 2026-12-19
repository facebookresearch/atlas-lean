/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.NonreturnHubArrowFibers
import Mathlib.Tactic

/-! # Unoriented nonreturn traces at a hub

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, p. 36. Vadhan evolves probabilities by walking between vertices. Here even the direction of each recorded trace is missing and no out-and-back trace is supplied. -/

namespace NonreturnHubArrowFibersTest
open MathlibExt.Probability.NonreturnHubArrowFibers

example : pass 4 3 2 1 = pass 4 3 1 2 ∧ pass 4 3 2 1 ≠ pass 4 3 2 2 := by norm_num [pass]

end NonreturnHubArrowFibersTest
