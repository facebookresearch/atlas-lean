/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.MarkovPrefixCollision
import Mathlib.Tactic

open InformationTheory

-- Independent paths from a common state have genuinely different expected lifetimes
-- according to the starting state. For rows 1/2,1/4 these are 19/9 and 7/3 transitions.
example :
    let S := Nat.rec (motive := fun _ => ℝ × ℝ) (1,1)
      (fun _ z => ((1-1/2)^2*z.1+(1/2)^2*z.2,(1-1/4)^2*z.1+(1/4)^2*z.2))
    (∑' n : ℕ,(S n).1)=19/9 ∧ (∑' n : ℕ,(S n).2)=7/3 := by
  intro S
  have h := markov_prefix_collision (1/2) (1/4) ⟨by norm_num,by norm_num⟩ ⟨by norm_num,by norm_num⟩
  have a := h.2.2.2.1.tsum_eq; have b := h.2.2.2.2.tsum_eq
  change (∑' n : ℕ,(S n).1)=_ at a; change (∑' n : ℕ,(S n).2)=_ at b
  exact ⟨by rw [a]; norm_num,by rw [b]; norm_num⟩
