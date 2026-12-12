/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.InteriorAbsoluteRiskProbes
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let t := fun _ : ℕ => (1/2:ℝ)
    let F := fun i : ℕ => if i=0 then (1/5:ℝ) else if i=1 then 11/20 else 7/10
    let G := fun i : ℕ => if i=0 then (1/4:ℝ) else if i=1 then 1/2 else 3/4
    let node := fun (U : ℕ → ℝ) k => (∑ i∈range 3,(1-U i))+(∑ i∈range k,(2*U i-1))
    F 0≠G 0 ∧ ∀ i<3,(1-t i)*node F i+t i*node F (i+1)=(1-t i)*node G i+t i*node G (i+1) := by
  intro t F G node
  refine ⟨by norm_num [F,G],((interior_absolute_risk_probes 3 t (by
    intro i _; constructor <;> norm_num [t])).1 F G).mpr ?_⟩
  refine ⟨1/20,by norm_num [t,prod_range_succ],?_⟩
  intro i hi; interval_cases i <;> norm_num [F,G,t,prod_range_succ]
