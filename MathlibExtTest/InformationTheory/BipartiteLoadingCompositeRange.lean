/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BipartiteLoadingCompositeRange
import Mathlib.Tactic

open InformationTheory Finset Real

-- Cross covariance one and both standard deviations two allow common loading 9/4.
example : ∃ a b : Unit → ℝ,(∀ i j,a i*b j=1) ∧ (∀ i,0<a i ∧ a i≤2) ∧
    (∀ j,0<b j ∧ b j≤2) ∧ (∑ i,a i)+(∑ j,b j)=9/4 := by
  let u := fun _ : Unit => (1:ℝ); let s := fun _ : Unit => (2:ℝ)
  have h := (bipartite_loading_composite_range u s u s () () (by simp [u])
    (by simp [u]) (by simp [s]) (by simp [u,s]) (by simp [u,s]) (by norm_num [u,s])).2 (9/4)
  obtain ⟨a,b,fit,sum⟩ := h.mpr (by constructor <;> norm_num [u,s])
  exact ⟨a,b,by simpa [u] using fit.1,fit.2.1,fit.2.2,sum⟩
