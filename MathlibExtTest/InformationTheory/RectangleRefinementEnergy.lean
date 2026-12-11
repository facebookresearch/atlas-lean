/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RectangleRefinementEnergy
import Mathlib.Tactic

open InformationTheory Finset

-- For a four-cell equally likely split with signal confined to one corner,
-- the sharper witness bound is attained and exceeds four times the squared contrast.
example : let f := fun j : Bool × Bool => if j = (true,true) then (1:ℝ) else 0
    let p := fun _ : Bool × Bool => (1/4:ℝ)
    let μ := ∑ j, p j * f j
    let D := p (true,true) * (f (true,true) - μ)
    (∑ j, p j * (f j)^2) - μ^2 = D^2 / (p (true,true)*(1-p (true,true))) ∧
      4*D^2 < D^2 / (p (true,true)*(1-p (true,true))) := by
  intro f p μ D
  have mu : μ = 1/4 := by norm_num [μ,p,f,Fintype.sum_prod_type,Fintype.sum_bool]
  have h := rectangle_refinement_energy p f (by intros; norm_num [p])
    (by norm_num [p,Fintype.sum_prod_type,Fintype.sum_bool]) (true,true)
    (by norm_num [p]) (by norm_num [p])
  refine ⟨h.2.2.mpr ?_,by norm_num [D,mu,p,f]⟩
  intro j ne _; change f j = (μ-p (true,true)*f (true,true))/(1-p (true,true))
  norm_num [ne,f,mu,p]
