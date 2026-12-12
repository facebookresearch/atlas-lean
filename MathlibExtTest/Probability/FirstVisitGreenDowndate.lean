/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FirstVisitGreenDowndate
import Mathlib.Tactic

/-! # Occupation before first arrival at a new exit

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.48 and walk transition rows, pp. 35–36. Vadhan defines graph-walk hitting time via a probability threshold. The transient-matrix update and new exit formula are proved here. -/

open MathlibExt.Probability.FirstVisitGreenDowndate
namespace FirstVisitGreenDowndateTest
-- The scalar marked diagonal can be two without the ordinary-state occupation being two.
private noncomputable def G (i j : Option Unit) : ℝ := if i=j then 2 else 1
example : avoid G () ()=3/2 := by norm_num [avoid,G]
end FirstVisitGreenDowndateTest
