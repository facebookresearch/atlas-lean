/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ThreeLagPathFlowPolarity
import Mathlib.Tactic

open InformationTheory

-- Stationary masses (1/2,1/3,1/6) and total flow 1/10 allow both splits below.
-- The quadratic read is 2 in both cases, yet the cubic reads cannot match.
example : let F := fun t : ℝ => 2*t^2+3*(2*t-1)^2+6*(1-t)^2
    let G := fun t : ℝ => t*(2*t+3*(2*t-1))^2+(1-t)*(6*(1-t)-3*(2*t-1))^2
    F (1/2)=2 ∧ F (7/10)=2 ∧ G (1/2)≠G (7/10) := by
  intro F G; have a : F (1/2)=2 := by norm_num [F]
  have b : F (7/10)=2 := by norm_num [F]
  refine ⟨a,b,?_⟩; intro eq
  have bad := (three_lag_path_flow_polarity 2 6 3 (1/2) (7/10) (by norm_num) (by norm_num)
    (by norm_num)).mp ⟨a.trans b.symm,eq⟩
  norm_num at bad
