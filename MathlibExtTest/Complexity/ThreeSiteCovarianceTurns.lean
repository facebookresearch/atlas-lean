/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThreeSiteCovarianceTurns
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (a b c : ℝ) (pa : 0<a) (pb : 0<b) (pc : 0<c) (sum : a+b+c=1) :
    let x : Fin 3 → ℝ := ![0,2,1]; let y : Fin 3 → ℝ := ![0,1,-1]
    let cov := fun t : ℝ => let w : Fin 3 → ℝ := ![a,b*t,c*t^2]; let s := ∑ i,w i
      (∑ i,w i*x i*y i)/s-((∑ i,w i*x i)/s)*((∑ i,w i*y i)/s)
    (cov 1=0 ∧ cov 2=0) ↔ a=3/5 ∧ b=1/10 ∧ c=3/10 := by
  intro x y cov
  have h := three_site_covariance_turns x y 1 2 (by norm_num) (by norm_num)
    (by norm_num [x,y]) (by norm_num [x,y]) (by norm_num [x,y]) a b c pa pb pc sum
  change (cov 1=0 ∧ cov 2=0) ↔ _ at h
  norm_num [x,y] at h ⊢; exact h
