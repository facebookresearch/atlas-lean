/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BoundedBiasLinearFusion
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

example {I : Type*} [Fintype I] [Nonempty I] (v : I → ℝ) (hv : ∀ i,0<v i)
    (w : I → ℝ) (one : (∑ i,w i)=1) : 1/(∑ i,1/v i)≤∑ i,v i*(w i)^2 := by
  obtain ⟨_,t,_,_,_,_,_,val,all⟩ := bounded_bias_linear_fusion (fun _ : I => 0) v
    (fun _ => le_rfl) hv
  have lb := (all w one).1
  rw [val] at lb
  have nn := sum_nonneg (s := univ) (fun i _ => mul_nonneg (hv i).le
    (sq_nonneg (w i-(1/v i)/(∑ j,1/v j))))
  simp at lb
  simp only [one_div] at nn ⊢
  linarith only [nn,lb]
