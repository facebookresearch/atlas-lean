/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.WeightedPivotEndpointShareAlias
public meta import CSLibExt.Algorithms.Lean.Probability.WeightedPivotEndpointShareAlias

import Mathlib.Tactic
open PivotShare Finset
-- Constant and increasing arithmetic rates give the same endpoint odds on a five-key interval.
example : agrees (fun _ => 1) (fun i => (i:ℚ)+1) 0 3 := by norm_num [agrees,sum_range_succ]
private def w (i : Nat) : ℚ := if i=3 then 2 else 1
-- The three-key odds change from two to three. The four-key reading removes the free scale ratio.
example (v : Nat → ℚ) (pos : ∀ j,0<v j) (three : ∀ j,j+2≤3 → agrees w v j 1)
    (four : ∀ j,j+3≤3 → agrees w v j 2) : ∃ a>0,∀ j≤3,v j=a*w j := by
  have wp (i : Nat) : 0<w i := by dsimp [w]; split_ifs <;> norm_num
  apply (aliases 3 (by decide) w wp).1 _ v pos three four
  exact ⟨0,by decide,by norm_num [w]⟩
