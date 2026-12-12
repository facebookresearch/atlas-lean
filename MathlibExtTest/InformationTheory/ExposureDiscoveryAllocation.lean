/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ExposureDiscoveryAllocation
import Mathlib.Tactic

open Finset Real InformationTheory

-- With unit rates and rewards 4 and 1, budget log 2 is best spent entirely on
-- the high-reward source. Moving it all to the second source strictly loses.
example : let w := fun b : Bool => if b then (4:ℝ) else 1
    let u := fun i => max 0 (log (w i*1/2))/1
    let x := fun b : Bool => if b then (0:ℝ) else log 2
    let Y := fun z : Bool → ℝ => ∑ i,w i*(1-exp (-1*z i))
    Y x<Y u := by
  intro w u x Y
  have h := exposure_discovery_allocation w (fun _ => 1) 2
    (by intro i; cases i <;> norm_num [w]) (by intros; norm_num) (by norm_num)
  have a : u true=log 2 := by norm_num [u,w,max_eq_right (log_nonneg (by norm_num : (1:ℝ)≤2))]
  have b : u false=0 := by
    norm_num [u,w,max_eq_left (log_nonpos (by norm_num : 0≤(1/2:ℝ)) (by norm_num))]
  have ok : (∀ i,0≤x i) ∧ (∑ i,x i)=(∑ i,u i) := by
    exact ⟨by intro i; cases i <;> simp [x,log_nonneg (by norm_num : (1:ℝ)≤2)],
      by simp [x,a,b]⟩
  have le := h.1.2 ⟨x,ok,rfl⟩; have eq := (h.2 x ok).2
  refine lt_of_le_of_ne le ?_; intro e; have t := congrFun (eq.mp e) true
  change (0:ℝ)=u true at t; rw [a] at t; exact (log_pos (by norm_num : (1:ℝ)<2)).ne t
