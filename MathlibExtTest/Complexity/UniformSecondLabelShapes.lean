/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UniformSecondLabelShapes
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (a b c : ℝ) (pa : 0 < a) (pb : 0 < b) (pc : 0 < c)
    (s : a + b + c = 1) (ord : a < b) :
    let r := fun x y z : ℝ => y*x/(1-y)+z*x/(1-z)
    (r a b c=1/3 ∧ r b c a=1/3 ∧ r c a b=1/3) ↔ (a=1/4 ∧ b=1/2 ∧ c=1/4) := by
  intro r; refine (uniform_second_label_shapes a b c pa pb pc s).trans ⟨?_,?_⟩
  · rintro (⟨h,i,j⟩|⟨h,i,j⟩|⟨h,i,j⟩|⟨h,i,j⟩) <;>
      first | exact ⟨h,i,j⟩ | exfalso; linarith only [h,i,ord]
  · intro h; exact Or.inr (Or.inr (Or.inl h))
