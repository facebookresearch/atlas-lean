/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RandomCapLogScore
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- At a three-step deterministic horizon include the entire surviving tail on the
-- last atom. Direct expectation recovers the first three terms of the log series.
example (p r : ℝ) (pr : 0<r) :
    let score := fun n : ℕ => ∑ i∈range n,1/(((i:ℝ)+1)*r^(i+1))
    (∑ k∈range 3,(1-p*r)*(p*r)^k*score k)+(p*r)^3*score 3=p+p^2/2+p^3/3 := by
  intro score; norm_num [score,Finset.sum_range_succ]; field_simp; ring
