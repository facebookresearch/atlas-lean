/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RootedTriangleWalkIdentification
import Mathlib.Tactic

/-! # Positive transition tables from rooted triangular paths

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walks and transition matrices, pp. 35–37. Vadhan describes random walks and transition matrices. The rooted closed-path measurements and uniqueness from positivity are proved here. -/

open MathlibExt.Probability.RootedTriangleWalkIdentification
namespace RootedTriangleWalkIdentificationTest
example : loopMass (fun _ _ : Unit ↦ (1/2:ℝ)) () () ()=1/8 := by norm_num [loopMass]
end RootedTriangleWalkIdentificationTest
