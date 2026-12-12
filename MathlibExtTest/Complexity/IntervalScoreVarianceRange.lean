/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.IntervalScoreVarianceRange
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example {I : Type*} [Fintype I] (w l h : I → ℝ) (pw : ∀ i,w i∈Set.Ioo (0:ℝ) 1)
    (one : (∑ i,w i)=1) (lh : ∀ i,l i≤h i) :
    ∃ b : I → ℝ,(∀ i,b i=l i ∨ b i=h i) ∧ ∀ z∈Set.Icc l h,
      (∑ i,w i*(z i-(∑ j,w j*z j))^2)≤∑ i,w i*(b i-(∑ j,w j*b j))^2 := by
  obtain ⟨_,_,b,bm,range,_,ends,_⟩ := interval_score_variance_range w l h pw one lh
  refine ⟨b,ends b bm rfl,?_⟩; intro z hz
  have h := Set.mem_image_of_mem (fun v => ∑ i,w i*(v i-(∑ j,w j*v j))^2) hz
  rw [range] at h; exact h.2
