/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PrefixCollisionBranches
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (q : ℕ → ℝ) (init : q 0=1) (tail : ∀ j,q (j+1)=5/8) :
    let F := fun a s : ℝ => a*(1-s)^2+s^2
    let fit := fun s : ℕ → ℝ => (∀ j,s j∈Set.Ioo (0:ℝ) 1) ∧
      Nat.rec (motive := fun _ => ℝ) 1 (fun j a => F a (s j))=q
    (∃ s,fit s) ∧ ¬∃! s,fit s := by
  intro F fit
  have pos j : 0<q j := by cases j <;> simp [init,tail]
  obtain ⟨exist,_,unique⟩ := prefix_collision_branches q init pos
  have ok j : q j/(1+q j)≤q (j+1) ∧ q (j+1)<1 := by cases j <;> rw [tail] <;> norm_num [init,tail]
  refine ⟨exist.mpr ok,fun one => ?_⟩
  have no := (unique ok).mp one 0
  apply no; norm_num [init,tail]
