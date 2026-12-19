/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoReadUnbiasedMinimax
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let p : ℝ := 3/4; let q : ℝ := 7/8; let d := q-p
    let A := p*(1-p); let B := q*(1-q)
    let F := fun c => A*(1/(2*d^2)-c+(A+d^2/2)*c^2)
    let G := fun c => B*(1/(2*d^2)+c+(B+d^2/2)*c^2)
    ∀ c : ℝ,max (F (64/25)) (G (64/25))≤max (F c) (G c) ∧
      (max (F c) (G c)=max (F (64/25)) (G (64/25)) ↔ c=64/25) := by
  intro p q d A B F G; obtain ⟨s,_,h,_,opt⟩ := (two_read_unbiased_minimax p q
    (by norm_num [p]) (by norm_num [p,q]) (by norm_num [q]) (by norm_num [p,q])).2.2
  have eq := h (by norm_num [p,q]); norm_num [p,q] at eq; rw [eq] at opt; exact opt
