/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MissingRateMinimaxSurvival
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- The contact-point constraint is a genuine restriction on positive mixtures:
-- four and one can match the target at a middle exposure, but then fail the bound.
example :
    let F := fun x : ℚ => (3*x+4*x^4)/7
    F (1/2)=(1/2)^2 ∧ F (1/4)-(1/4)^2>1/30 ∧ (1/30:ℝ)>Real.sqrt 3/54 := by
  intro F; norm_num [F]; have s := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  nlinarith only [s,sq_nonneg (Real.sqrt 3-9/5)]
