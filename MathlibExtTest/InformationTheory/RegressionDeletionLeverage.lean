/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RegressionDeletionLeverage
import Mathlib.Tactic

open Finset InformationTheory

-- Delete the last row of a three-row intercept-only fit. The residual at the
-- omitted response six grows from three to 9/2; the two retained rows have RSS 9/2.
example : let y : Fin 3 → ℝ := ![0,3,6]
    let F : Fin 3 → ℝ := fun _ => 3-(1*(y 2-3)/(1-1*(1/3)))*(1/3)
    y 2-F 2=9/2 ∧ (∑ i ∈ univ.erase (2 : Fin 3),(y i-F i)^2)=9/2 := by
  intro y F
  let S : Submodule ℝ (Fin 3 → ℝ) :=
    { carrier := {z | ∀ i,z i=z 0}
      zero_mem' := by intro; rfl
      add_mem' := by intro a b ha hb i; exact congrArg₂ (·+·) (ha i) (hb i)
      smul_mem' := by intro c a ha i; exact congrArg (fun u : ℝ => c*u) (ha i) }
  have h := regression_deletion_leverage S (fun _ => 1) y (fun _ => 3) (fun _ => 1/3) 2
    (by intros; norm_num) (by intro; rfl) (by intro; rfl)
    (by intro z hz; change ∀ i,z i=z 0 at hz; rw [Fin.sum_univ_three,hz 1,hz 2]; norm_num [y])
    (by intro z hz; change ∀ i,z i=z 0 at hz; rw [Fin.sum_univ_three,hz 1,hz 2]; ring) (by norm_num)
  have a := h.2.1; have b := h.2.2.1
  change y 2-F 2=_ at a; change (∑ i ∈ univ.erase (2 : Fin 3),1*(y i-F i)^2)=_ at b
  simp only [one_mul] at b
  exact ⟨by rw [a]; norm_num [y],by rw [b]; norm_num [y,Fin.sum_univ_three]⟩
