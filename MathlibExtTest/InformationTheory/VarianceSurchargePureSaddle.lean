/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.VarianceSurchargePureSaddle
import Mathlib.Tactic

open InformationTheory

-- The more precise of two sensors need not be the least-favorable pure surcharge assignment.
example :
    let v := fun i : Fin 2 => if i=0 then (1:ℝ) else 2
    let S : Finset (Fin 2) := {0}
    let z := fun i => if i ∈ S then (2:ℝ) else 0
    let value := fun a : Fin 2 → ℝ => (∑ i, (v i+a i)⁻¹)⁻¹
    ∃ a : Fin 2 → ℝ, (∀ i, 0≤a i ∧ a i≤2) ∧ (∑ i,a i)=(∑ i,z i) ∧ value z<value a := by
  let v := fun i : Fin 2 => if i=0 then (1:ℝ) else 2
  have h := variance_surcharge_pure_saddle v (fun i => by dsimp [v]; split_ifs <;> norm_num)
    2 (by norm_num) ({0} : Finset (Fin 2)) (by simp)
  obtain ⟨⟨bounds,total⟩,strict⟩ := h.2.2 0 (by simp) 1 (by decide) (by norm_num [v])
  exact ⟨_,bounds,total,strict⟩
