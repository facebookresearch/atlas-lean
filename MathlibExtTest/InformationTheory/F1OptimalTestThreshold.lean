/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.F1OptimalTestThreshold

open InformationTheory Finset Set

-- A fair label with a binary observation correct three quarters of the time.
-- Predicting the observed label yields the best population F1 score, three quarters.
example : let u := fun x : Bool => if x then (3/8:ℝ) else 1/8
    let v := fun x : Bool => if x then (1/8:ℝ) else 3/8
    IsGreatest {s : ℝ | ∃ a : Bool → ℝ, (∀ x, a x ∈ Icc (0:ℝ) 1) ∧
      (2*∑ x, u x*a x)/((∑ x,u x)+∑ x,(u x+v x)*a x)=s} (3/4) := by
  intro u v
  obtain ⟨c,_,unique,_,_,opt,_,_⟩ := f1_optimal_test_threshold u v
    (fun x => by cases x <;> norm_num [u]) (fun x => by cases x <;> norm_num [v])
    (by norm_num [u,v,Fintype.sum_bool]) (by norm_num [u,Fintype.sum_bool])
  have hc : (3/8:ℝ)=c := unique (3/8) (by norm_num [u,v,Fintype.sum_bool])
  rw [←hc,show (2:ℝ)*(3/8)=3/4 by norm_num] at opt
  exact opt
