/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BinaryRobustConflictCover
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

example (u v : ℝ) (pu : 0≤u) (pv : 0≤v) :
    ∃ f : Unit → Bool,
      (if f ()=true then u else v)≤u ∧ (if f ()=true then u else v)≤v := by
  let w := fun b : Bool => if b then v else u
  let B := fun _ : Bool => ({()} : Finset Unit)
  obtain ⟨⟨f,_,_,opt⟩,_⟩ := binary_robust_conflict_cover id w (by rintro ⟨⟩ <;> assumption)
    B (fun _ => singleton_nonempty _)
  have l := opt (fun _ => true); have r := opt (fun _ => false)
  refine ⟨f,?_⟩; cases e : f () <;> simpa [B,w,e,sum_filter,Fintype.sum_bool] using And.intro l r
