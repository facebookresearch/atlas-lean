/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CrossedCalibrationEntropy
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example :
    let C := fun v : ℝ => negMulLog v+negMulLog (1-v)+negMulLog (1-v)+negMulLog v
    let H := fun y : Bool → ℝ => ∑ i,C (y i)
    (∀ y : Bool → ℝ,(∑ i,y i)=2/3 → (∀ i,y i∈Set.Icc (0:ℝ) 1) →
      H y≤H (fun _ => 1/3) ∧ (H y=H (fun _ => 1/3) ↔ ∀ i,y i=1/3)) := by
  intro C H
  obtain ⟨x,⟨mass,box⟩,_,_,opt⟩ := crossed_calibration_entropy (fun _ : Bool => 1)
    (fun _ => 1) (fun _ => 1) (2/3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Fintype.sum_bool]) (by norm_num [Fintype.sum_bool])
  let swap := fun i : Bool => x (!i)
  have fit := opt swap ⟨by simpa [swap,Fintype.sum_bool,add_comm] using mass,fun i => box (!i)⟩
  have z : swap=x := fit.2.mp (by simp [swap,add_comm])
  have same := congrFun z true; change x false=x true at same
  rw [Fintype.sum_bool,same] at mass; have val : x=fun _ => 1/3 := by
    funext i; cases i <;> linarith only [mass,same]
  intro y ym yb; have result := opt y ⟨ym,by simpa using yb⟩; rw [val] at result
  simpa only [C,H,funext_iff,sub_self,zero_add] using result
