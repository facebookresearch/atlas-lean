/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SpikeWindowExclusionBand
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Compute a window directly from the two branches of the Laplace CDF
-- rather than evaluating the reduced two-candidate objective. For a spike
-- at log 42 these distinct intervals switch in both directions.
example :
    let cdf := fun x : ℚ => if x≤1 then x/2 else 1-1/(2*x)
    let mass := fun z x : ℚ => cdf (x*z)-cdf (x/z)+
      (if x/z≤42 ∧ 42≤x*z then (4/7:ℚ) else 0)
    (mass 2 1<mass 2 (42/2)) ∧ mass 3 1=mass 3 (42/3) ∧
      mass (7/2) (42/(7/2))<mass (7/2) 1 ∧ mass 4 1=mass 4 (42/4) ∧
      mass 5 1<mass 5 (42/5) := by norm_num
