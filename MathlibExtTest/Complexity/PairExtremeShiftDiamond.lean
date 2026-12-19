/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PairExtremeShiftDiamond
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real in
example (w : ℝ) :
    let F := fun x : ℝ => 1/(1+exp (-x))
    let u := F (-log 3); let v := F (log 3)
    F 0=1/2 ∧ u=(F 0)^2 ∧ v=1-(1-F 0)^2 ∧
      (1/16≤|w-(1-(1-u)^2)| ∨ 1/16≤|w-v^2|) := by
  intro F u v; have a : u=1/4 := by norm_num [u,F,exp_log]
  have b : v=3/4 := by norm_num [v,F,exp_neg,exp_log]
  rw [a,b]; refine ⟨by norm_num [F],by norm_num [F],by norm_num [F],?_⟩
  by_contra! h; simp only [abs_lt] at h; linarith only [h.1.2,h.2.1]
