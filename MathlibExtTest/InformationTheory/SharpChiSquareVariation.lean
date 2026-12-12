/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.SharpChiSquareVariation

open InformationTheory MathlibExt.Probability.MarkovMixing

-- Beyond half variation the attainable frontier is not the weak bound 4 t².
example : ∃ a b : Bool → ℝ, (∀ x, 0 ≤ a x) ∧ (∀ x, 0 < b x) ∧
    ∑ x, a x = 1 ∧ ∑ x, b x = 1 ∧ tvDist a b = 3/4 ∧ ∑ x, (a x-b x)^2/b x = 3 := by
  have h := (sharp_chi_square_variation (A := Unit) (fun _ => 1) (fun _ => 1)
    (by simp) (by simp) (by simp) (by simp)).2 (3/4) (by constructor <;> norm_num)
  obtain ⟨a,b,ha,hb,hp,hq,ht,hχ⟩ := h
  exact ⟨a,b,ha,hb,hp,hq,ht,hχ.trans (by norm_num)⟩
