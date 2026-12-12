/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.OrderedCalibrationTwoLosses
import Mathlib.Tactic

open Finset Real InformationTheory

-- The empirical rates 4/5, 1/5 violate the required order. Both loss functions
-- strictly prefer the tied forecast to a feasible, strictly increasing forecast.
example : let p := fun i : Bool => if i then (1/5:ℝ) else 4/5
    let v := fun i : Bool => if i then (3/4:ℝ) else 1/4
    let H := fun f : Bool → ℝ => ∑ i, (-p i*log (f i)-(1-p i)*log (1-f i))
    H (fun _ => 1/2) < H v := by
  intro p v H
  let u : Bool → ℝ := fun _ => 1/2
  let edge := fun i j : Bool => i=false ∧ j=true
  let t := fun i j : Bool => if i=false ∧ j=true then (3/10:ℝ) else 0
  have h := ordered_calibration_two_losses (fun _ => 1) p u edge t (by intros; norm_num)
    (by intro i j; cases i <;> cases j <;> norm_num [t])
    (by intro i j; cases i <;> cases j <;> simp [t,edge,u])
    (by intro i; cases i <;> norm_num [t,p,u,Fintype.sum_bool])
    ⟨by intro i; norm_num [u,Set.mem_Ioo],by intros; exact le_rfl⟩ v
    ⟨by intro i; cases i <;> norm_num [v,Set.mem_Ioo],by rintro i j ⟨rfl,rfl⟩; norm_num [v]⟩
  have nn : 0 ≤ ∑ i : Bool, 1*(u i*log (u i/v i)+(1-u i)*log ((1-u i)/(1-v i))) := by
    have good : 0 ≤ log (2:ℝ)+log (2/3) := by
      rw [←log_mul (by norm_num) (by norm_num)]; apply log_nonneg; norm_num
    norm_num [u,v,Fintype.sum_bool]; linarith only [good]
  have le := nn.trans h.2.1
  simp only [one_mul,sub_nonneg] at le
  refine lt_of_le_of_ne le ?_; intro e
  have same := (h.2.2.2.mp (by simpa only [one_mul] using e))
  have bad := congrFun same false; norm_num [u,v] at bad
