/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PosteriorVarianceDisagreement
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Start with probabilities 2/3 and 1/3, not odds. Compute each actual Bernoulli
-- posterior second centered moment and compare at evidence 1, 2 and 1/2.
example :
    let update := fun (p x : ℚ) => x*p/(x*p+1-p)
    let var := fun q : ℚ => q*(1-q)^2+(1-q)*(0-q)^2
    let gap := fun x => var (update (2/3) x)-var (update (1/3) x)
    gap 1=0 ∧ gap 2= -(9/100) ∧ gap (1/2)=9/100 := by
  intro update var gap; norm_num [update,var,gap]
