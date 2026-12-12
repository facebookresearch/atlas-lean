/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CoarsestWalkLabelRefinement
import Mathlib.Tactic

/-! # Coarsest stable labels for a finite walk

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walk transition rows, pp. 35–36. Vadhan evolves a finite walk using its transition table. The state-equivalence refinement and its maximality are derived here, not an assertion about hidden filtering under a special initial law. -/

open MathlibExt.Probability.CoarsestWalkLabelRefinement Finset
namespace CoarsestWalkLabelRefinementTest
-- If both observed states have identical transition rows, a single row test cannot
-- split their equivalence. This includes rows with zeros.
private def P (_ j : Bool) : ℝ := if j then 1 else 0
example : refine P (univ : Finset (Bool × Bool)) = univ := by
  classical
  ext p; simp [refine,P]
end CoarsestWalkLabelRefinementTest
