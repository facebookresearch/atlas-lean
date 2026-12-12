/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PowerMaximumQuantizer
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example : ∃ z∈Set.Ioo (3/5:ℝ) (2/3),z^2+z=1 ∧
    ∀ t∈Set.Ioo (0:ℝ) 1,
      let V := fun t : ℝ => t^2*(1-t^2)*((2/3)*(1-t^3)/(1-t^2)-(2/3)*t)^2
      V t=V z ↔ t=z := by
  obtain ⟨z,h,p,max,_⟩ := power_maximum_quantizer 1
  have root : z^2+z=1 := by norm_num [Finset.sum_range_succ] at p; linarith only [p]
  have low : 3/5<z := by
    by_contra! r; nlinarith only [r,root,mul_nonneg (sub_nonneg.mpr r) (show 0≤3/5+z by linarith [h.1])]
  have hi : z<2/3 := by
    by_contra! r; nlinarith only [r,root,mul_nonneg (sub_nonneg.mpr r) (show 0≤2/3+z by linarith [h.1])]
  refine ⟨z,⟨low,hi⟩,root,fun t ht => ?_⟩
  have w := (max t ht).2; norm_num at w ⊢; exact w

-- Integrating the density of the maximum gives the two inputs to the fitted centroids.
example (n : ℕ) (t : ℝ) :
    (∫ x in (0:ℝ)..t,((n:ℝ)+1)*x^n)=t^(n+1) ∧
    (∫ x in (0:ℝ)..t,x*(((n:ℝ)+1)*x^n))=((n:ℝ)+1)/((n:ℝ)+2)*t^(n+2) := by
  have eq x : (x:ℝ)*(((n:ℝ)+1)*x^n)=((n:ℝ)+1)*x^(n+1) := by rw [pow_succ]; ring
  simp_rw [eq,intervalIntegral.integral_const_mul,integral_pow]
  push_cast; simp; constructor <;> field_simp; ring
