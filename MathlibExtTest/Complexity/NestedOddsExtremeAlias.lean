/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NestedOddsExtremeAlias
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let p := fun i : ℕ => if i=0 then (1/3:ℝ) else if i=1 then 1/2 else 4/5
    let q := fun i : ℕ => if i=0 then (1/5:ℝ) else if i=1 then 1/3 else 2/3
    let V := fun x : ℝ => x*(1-x)
    let R := fun (p : ℕ → ℝ) i => (p i*(1-p (i+1)))^2/(V (p i)*V (p (i+1)))
    p≠q ∧ (∀ i<2,R p i=R q i) ∧ p 0*(1-p 2)=q 0*(1-q 2) := by
  intro p q V R
  have h := nested_odds_extreme_alias 2 p q
    (by intro i hi; interval_cases i <;> norm_num [p]) (by intro i hi; interval_cases i <;> norm_num [q])
  refine ⟨fun e => ?_,h.mpr (Or.inr ?_)⟩
  · have v := congrFun e 0; norm_num [p,q] at v
  · intro i hi; interval_cases i <;> norm_num [p,q]
