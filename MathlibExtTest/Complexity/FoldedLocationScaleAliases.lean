/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FoldedLocationScaleAliases
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example {I : Type*} [Fintype I] (w z : I → ℝ) (h0 : (∑ i,w i)=1)
    (h1 : (∑ i,w i*z i)=0) (h2 : (∑ i,w i*z i^2)=1) (h3 : (∑ i,w i*z i^3)=0)
    (h4 : (∑ i,w i*z i^4)=2) :
    let H := fun t : ℝ => 1+4*t-(5-2)*t^2
    ∀ y : ℝ,H (1/2)=H y ↔ y=1/2 ∨ y=5/6 := by
  intro H y; have h := ((folded_location_scale_aliases w z 2 h0 h1 h2 h3 h4
    (by constructor <;> norm_num)).2.2.2.1 (1/2) y)
  change H (1/2)=H y ↔ _ at h; rw [h]; constructor <;> rintro (e|e)
  · exact Or.inl e.symm
  · right; linarith only [e]
  · exact Or.inl e.symm
  · right; linarith only [e]
