/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CyclicThreeLawAgreement
import Mathlib.Tactic

open Finset InformationTheory

-- Two agreements can each reach their pairwise maximum, but then the third
-- must vanish. A demand of one sixth on that remaining pair is infeasible.
example : let ok := fun (p : Bool → Bool → Bool → ℝ) => (∀ a b c,0 ≤ p a b c) ∧
      (∑ a,∑ b,∑ c,p a b c)=1 ∧ (∑ b,∑ c,p true b c)=1/2 ∧
      (∑ a,∑ c,p a true c)=1/2 ∧ (∑ a,∑ b,p a b true)=1/2
    let yes := fun z : ℝ => ∃ p,ok p ∧ (∑ c,p true false c)=1/2 ∧
      (∑ a,p a true false)=1/2 ∧ (∑ b,p false b true)=z
    yes 0 ∧ ¬yes (1/6) := by
  intro ok yes
  have h := cyclic_three_law_agreement.1 (1/2) (1/2)
  exact ⟨(h 0).mpr (by norm_num),fun e => (by norm_num : ¬((1/2:ℝ)+1/2+1/6 ≤ 1)) ((h _).mp e).1⟩
