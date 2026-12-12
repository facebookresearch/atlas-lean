/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.EmpiricalDonorPoolingRisk
import Mathlib.Tactic

open Finset InformationTheory

-- The donors 0 and 2, two missing entries, and two completed panels give
-- squared risk 17/16 at target zero: one unit is common to both completions.
example : let y : Fin 2 → ℝ := ![0,2]
    let E : (ℝ → ℝ) → ℝ := Nat.rec (fun g : ℝ → ℝ => g 0)
      (fun _ f g => (∑ i,f (fun x => g (x+(y i-1)/8)))/2) 4
    E (fun x => (1+x)^2)=17/16 := by
  intro y E
  have h := ((empirical_donor_pooling_risk 1 2 1).1 y 0).2
  have st (f : Fin (1+1) → ℝ) : (∑ i,f i)=f 0+f 1 := Fin.sum_univ_two f
  norm_num [st,Fin.sum_univ_two,y,E] at h ⊢
  exact h
