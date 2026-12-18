/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.CommonBackgroundKlCurvature

open InformationTheory Finset Real

-- Opposite point masses need not dominate one another. At a fair background the first
-- derivative is 0 and the curvature is 4.
example :
    let q := fun _ : Bool => (1/2:ℝ)
    let p := fun b : Bool => if b then (1:ℝ) else 0
    let r := fun b : Bool => if b then (0:ℝ) else 1
    let mix := fun (s : Bool → ℝ) (t : ℝ) x => q x + t * (s x - q x)
    let D := fun t => ∑ x, mix p t x * (log (mix p t x) - log (mix r t x))
    HasDerivAt D 0 0 ∧ HasDerivAt (deriv D) 4 0 := by
  intro q p r mix D
  have h := common_background_kl_curvature q p r (by intro b; norm_num [q])
    (by intro b; cases b <;> norm_num [p]) (by intro b; cases b <;> norm_num [r])
    (by norm_num [q]) (by norm_num [p]) (by norm_num [r])
  have hC : (∑ x, (p x - r x) ^ 2 / q x) = 4 := by norm_num [q, p, r, Fintype.sum_bool]
  exact ⟨h.2.1, hC ▸ h.2.2.1⟩
