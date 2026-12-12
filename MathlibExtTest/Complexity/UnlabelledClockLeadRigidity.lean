/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UnlabelledClockLeadRigidity
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let r := fun k : ℕ => if k%2=0 then (1/4:ℝ) else 3/4
    let s := fun k : ℕ => if k%2=0 then (3/4:ℝ) else 1/4
    r 0≠r 1 ∧ ∀ k d,leadProduct r k d+leadProduct s k d=leadProduct r 0 d+leadProduct s 0 d := by
  intro r s; have h := unlabelled_clock_lead_rigidity r s
    (by intro k; dsimp only [r]; split_ifs <;> norm_num)
    (by intro k; dsimp only [s]; split_ifs <;> norm_num)
    (by intro k; dsimp only [r,s]; split_ifs <;> norm_num)
  refine ⟨by norm_num [r],h.2.mp (Or.inr ?_)⟩
  intro k; dsimp only [r,s]; split_ifs <;> first | omega | norm_num
