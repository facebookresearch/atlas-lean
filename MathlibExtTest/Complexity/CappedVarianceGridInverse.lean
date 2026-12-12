/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CappedVarianceGridInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (s : ℕ → ℝ) (box : ∀ i<2,s i∈Set.Ioo (0:ℝ) 1) :
    let p := fun k : ℕ => if k=0 then (3/4:ℝ) else 1/4
    let V := fun (u : ℕ → ℝ) (k : ℕ) (z : ℝ) =>
      (∑ i∈range k,(2*(i:ℝ)+1)*u i)+(2*k*z+z^2)*u k-((∑ i∈range k,u i)+z*u k)^2
    (∀ k<2,∀ z∈({0,1/2,1}:Finset ℝ),V p k z=V s k z) → s 0=3/4 ∧ s 1=1/4 := by
  intro p V obs
  have h := (capped_variance_grid_inverse 0 p s
    (by intro i _; dsimp only [p]; split_ifs <;> constructor <;> norm_num) box (by norm_num [p])).mp obs
  exact ⟨by simpa [p] using (h 0 (by decide)).symm,by simpa [p] using (h 1 (by decide)).symm⟩
