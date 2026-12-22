/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PenultimateSuccessCutoff
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let r := fun _ : ℕ => (2:ℝ)
    let S := fun k => ∑ j∈range k,r j
    let V := Nat.rec (motive := fun _ => ℝ) 0 (fun k v => v+r k*max (S k) v)
    V 2≤S 2 ∧ ¬V 3≤S 3 := by
  intro r S V; have cut := (penultimate_success_cutoff r (by simp [r])).1
  refine ⟨(cut 2).1.mpr ?_,(cut 3).1.not.mpr ?_⟩ <;> norm_num [r,sum_range_succ]
