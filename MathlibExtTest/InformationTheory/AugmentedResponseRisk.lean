/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.AugmentedResponseRisk
import Mathlib.Tactic

open Finset InformationTheory

-- With actual assignment 1/2 and working assignment 1/3, neither working
-- mean (0,7/2) is right. The contrast is nonetheless unbiased and has zero variance.
example : let V := fun u v : ℝ => v-u
    let E := fun u v (F : ℝ → ℝ) => (1-1/2)*F (V u v-(1-u)/(1-1/3))+
      (1/2)*F (V u v+(3-v)/(1/3))
    E 0 (7/2) id=2 ∧ E 0 (7/2) (fun z => (z-E 0 (7/2) id)^2)=0 := by
  intro V E
  have h := augmented_response_risk (fun _ : Unit => 1) (fun _ => 1) (fun _ => 1) (fun _ => 3)
    (by simp) (by simp) (1/2) (1/3) ⟨by norm_num,by norm_num⟩ ⟨by norm_num,by norm_num⟩ 0 (7/2)
  have val : E 0 (7/2) id=2 := by norm_num [V,E]
  have tie := h.2.2 (by norm_num); simp at tie
  exact ⟨val,by simpa [E,V] using (tie.mp (by norm_num))⟩
