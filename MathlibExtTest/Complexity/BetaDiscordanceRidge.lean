/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BetaDiscordanceRidge
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (t : ℝ) (ht : 1≤t) :
    let h : ℝ := 1/8; let R := fun u : ℝ => (u+1)*(h*u+1)/((u+2)*(u+3))
    (R t=3/16 ↔ t=1 ∨ t=2) ∧
      ((1/2:ℝ)*(1-1/2)*1/(1+1)=h ∧ (1/4:ℝ)*(1-1/4)*2/(2+1)=h) := by
  intro h R
  have v := (beta_discordance_ridge (1/8) (by norm_num) (by norm_num)).2.2.2.2
    1 (by norm_num) t (by convert ht using 1; norm_num)
  refine ⟨?_,by norm_num [h]⟩; convert v using 2 <;> norm_num [R,h]
