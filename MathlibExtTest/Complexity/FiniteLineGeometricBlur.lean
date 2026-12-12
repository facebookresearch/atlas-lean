/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FiniteLineGeometricBlur
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (t : ℝ) (ht : t∈Set.Ico (0:ℝ) 1) :
    let g := fun i : ℕ => if i=1 then (1:ℝ) else 2
    let ok := ∃ x l r : ℕ → ℝ,(∀ i≤2,0≤x i) ∧ l 0=x 0 ∧ r 2=x 2 ∧
      (∀ i<2,l (i+1)=x (i+1)+t*l i ∧ r i=x i+t*r (i+1)) ∧ ∀ i≤2,g i=l i+r i-x i
    ok ↔ 4*t≤1+t^2 := by
  intro g ok
  have h := (finite_line_geometric_blur 2 (by decide) g (by intro i _; dsimp only [g]; split_ifs <;> norm_num)).2.1 t ht
  constructor
  · rintro ⟨x,l,r,px,left,right,step,obs⟩
    have v := h.mp ⟨x,px,l,r,left,right,step,obs⟩ 1 (by decide); norm_num [g] at v; linarith only [v]
  · intro v; obtain ⟨x,px,l,r,a,b,c,d⟩ := h.mpr (by
      intro i hi; interval_cases i <;> norm_num [g] <;> linarith only [v,ht.2])
    exact ⟨x,l,r,px,a,b,c,d⟩
