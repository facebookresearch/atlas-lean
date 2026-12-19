/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BinaryKappaPrevalence
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (x : ℝ) (pos : 0 < x) :
    let dis := fun a b : ℝ => a*(1-b)+(1-a)*b
    let rate := fun s : ℝ => ((1/4)+s*(3/4))/(1+s)
    let K := fun s : ℝ => 1-((3/8+s*(3/8))/(1+s))/dis (rate s) (rate s)
    1/K x-1/K 1=(3/4)*(x-1)^2/x := by
  intro dis rate K
  have z := ((binary_kappa_prevalence (1/4) (3/4) (1/4) (3/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.1 x pos).2.2
  norm_num [K,rate,dis] at z ⊢; rw [z]; field_simp [pos.ne']; ring
