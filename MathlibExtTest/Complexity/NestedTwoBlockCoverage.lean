/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NestedTwoBlockCoverage
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Set in
example :
    let mass := fun (g l r : ℝ) => max 0 (min r 1-max l 0)/3+
      max 0 (min r (g+9)-max l (g+1))/12
    mass 4 0 1=1/3 ∧ mass 4 5 13=2/3 ∧ mass 4 0 9=2/3 ∧
      ((∃ x : ℝ → ℝ,(∀ m∈Icc (0:ℝ) 1,
        let ok := fun y => y∈Icc (0:ℝ) (1/3) ∧ m-y∈Icc (0:ℝ) (2/3)
        let W := fun y => 3*y+12*(m-y)+(if 0<y ∧ y<m then 4 else 0)
        ok (x m) ∧ ∀ y,ok y → W (x m)≤W y) ∧ MonotoneOn x (Icc (0:ℝ) 1) ∧
        MonotoneOn (fun m => m-x m) (Icc (0:ℝ) 1)) → False) := by
  intro mass; refine ⟨by norm_num [mass],by norm_num [mass],by norm_num [mass],?_⟩
  intro h; have v := (nested_two_block_coverage 3 12 4 (1/3) (2/3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mp (by convert h using 2; norm_num)
  norm_num at v

-- Every real interval pays at least the split cost. Here x and y are the actual
-- lengths of its intersections with [0,u] and [v,w], not freely chosen budgets.
example (l r u v w : ℝ) (lr : l≤r) :
    let x := max 0 (min r u-max l 0); let y := max 0 (min r w-max l v)
    x+y+(if 0<x ∧ 0<y then v-u else 0)≤r-l := by
  intro x y
  have bound t k : max 0 (min r t-max l k)≤r-l := by
    apply max_le (sub_nonneg.mpr lr); linarith only [min_le_left r t,le_max_left l k]
  have xl : x≤r-l := bound _ _; have yl : y≤r-l := bound _ _
  have pos t k (h : 0<max 0 (min r t-max l k)) : max 0 (min r t-max l k)=min r t-max l k := by
    rw [max_eq_right]; by_contra! e; rw [max_eq_left e.le] at h; exact lt_irrefl _ h
  split
  · rename_i hit; rw [show x=min r u-max l 0 from pos _ _ hit.1,
      show y=min r w-max l v from pos _ _ hit.2]
    linarith only [min_le_right r u,le_max_left l (0:ℝ),min_le_left r w,le_max_right l v]
  · rename_i no; by_cases a : 0<x
    · have h : y≤0 := le_of_not_gt (fun b => no ⟨a,b⟩); linarith only [h,xl]
    · linarith only [le_of_not_gt a,yl]
