/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.RobustLikelihoodDivergences

open InformationTheory Real Finset Set

-- The likelihood score separates two bits; both competing laws move mass farther apart.
example := by
  let p₀ := fun _ : Bool => (1 : ℝ) / 2
  let p₁ := fun b : Bool => if b then (3 : ℝ) / 4 else 1 / 4
  let q₀ := fun b : Bool => if b then (1 : ℝ) / 4 else 3 / 4
  let q₁ := fun b : Bool => if b then (7 : ℝ) / 8 else 1 / 8
  have h := robust_likelihood_divergences p₀ p₁ q₀ q₁
    (by intro i; cases i <;> norm_num [p₀,p₁,q₀,q₁]) (by norm_num [p₀,p₁,q₀,q₁])
  exact h (by intro t _; norm_num [p₀,p₁,q₀,q₁]; split_ifs <;> norm_num; linarith)
    (by intro t _; norm_num [p₀,p₁,q₀,q₁]; split_ifs <;> norm_num; linarith)
