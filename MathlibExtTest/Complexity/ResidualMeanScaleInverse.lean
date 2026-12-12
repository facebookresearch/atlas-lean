/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ResidualMeanScaleInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (T : ℕ → ℝ) (pt : ∀ i≤2,0<T i) (one : T 0=1) (z : T 2=1/4) (b : ℝ) (pb : 0<b) :
    let M := fun i => b*(∑ j∈Ico (i+1) (2+1),T j)/T i
    M 0=3/2 → M 1=1 → b=2 ∧ T 1=1/2 := by
  intro M h j; let S := fun i : ℕ => if i=0 then (1:ℝ) else if i=1 then 1/2 else 1/4
  have core := (residual_mean_scale_inverse 2 (by decide) S T
    (by intro i hi; interval_cases i <;> norm_num [S]) pt (by norm_num [S]) one 2 b (by norm_num) pb).2.2
  have two : M 2=0 := by simp [M]
  have eq := core.mp ⟨by simpa [S] using z.symm,by
    intro i hi; change _=M i
    interval_cases i <;> norm_num [S,Finset.sum_Ico_eq_sum_range,Finset.sum_range_succ,h,j,two]⟩
  have v := eq.2 1 (by decide); norm_num [S] at v; exact ⟨eq.1.symm,v.symm⟩
