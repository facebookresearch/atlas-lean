/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.MarginalConstraintProjection

open InformationTheory Finset

-- Prescribed marginals may have zeros even though the two reference marginals are positive.
example := by
  let p := fun x : Bool => if x then (1:ℝ) else 0
  let r := fun _ : Bool => (1/2:ℝ)
  have law : (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1 := by
    constructor
    · intro x; cases x <;> norm_num [p]
    · norm_num [p]
  exact (marginal_constraint_projection p r p r law law (by norm_num [r]) (by norm_num [r])
    (by intro x; norm_num [r]) (by intro x; norm_num [r])).2.2.1
