/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PairMedianContaminationReach
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let e : ℝ := 1/3; let c := (1-e)^2
    let w : Option Unit → ℝ := fun i => i.elim (e^2) (fun _ => 2*e*(1-e)*1)
    let z := fun (t : ℝ) (i : Option Unit) => i.elim t (fun _ => 2*t-0)
    ∀ t : ℝ,∃ h : ℝ,
      c*(if 0<2*t then 1 else 0)+(∑ i,if h<z t i then w i else 0)≤1/2 ∧
      c*(if 2*t<0 then 1 else 0)+(∑ i,if z t i<h then w i else 0)≤1/2 := by
  intro e c w z; have ok := (pair_median_contamination_reach (fun _ : Unit => 1)
    (fun _ => 0) (by simp) (by simp) e (by constructor <;> norm_num [e])).2.mpr (by norm_num [e])
  simpa only [Fintype.sum_unique,zero_add,one_mul] using ok
