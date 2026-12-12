/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoItemListHistogramInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Polynomial

example (u v w z : ℝ[X]) (allNon : ∀ i,0≤u.coeff i ∧ 0≤v.coeff i ∧ 0≤w.coeff i ∧ 0≤z.coeff i)
    (p : u+v+w+z=1) (q : u+X*v+w+X*z=C (9/10)+C (1/10)*X)
    (r : u+v+X*w+X*z=C (1/10)+C (9/10)*X)
    (s : u+X*v+X*w+X^2*z=C (1/2)+C (1/2)*X^2) : False := by
  have h := (two_item_list_histogram_inverse 1 _ _ _ u v w z).mp
    ⟨fun i => (allNon i).1,fun i => (allNon i).2.1,fun i => (allNon i).2.2.1,
      fun i => (allNon i).2.2.2,by simp,p,q,r,s⟩
  let d := (X:ℝ[X])-1; have mon : d.Monic := by simpa [d] using (monic_X_sub_C (1:ℝ))
  have c : C (9/10:ℝ)+C (1/10:ℝ)=(1:ℝ[X]) := by rw [←map_add]; norm_num
  have half : C (1/2:ℝ)+C (1/2:ℝ)=(1:ℝ[X]) := by rw [←map_add]; norm_num
  have e1 : C (9/10:ℝ)+C (1/10:ℝ)*X-1=d*C (1/10:ℝ) := by dsimp [d]; linear_combination c
  have e2 : C (1/2:ℝ)+C (1/2:ℝ)*X^2-(C (9/10:ℝ)+C (1/10:ℝ)*X)-
      (C (1/10:ℝ)+C (9/10:ℝ)*X)+1=d^2*C (1/2:ℝ) := by
    dsimp only [d]; linear_combination -(1+X)*c+X*half
  have neg := h.2.2.2.2.2.1 0
  rw [e1,e2,mul_divByMonic_cancel_left _ mon,mul_divByMonic_cancel_left _ (mon.pow 2)] at neg
  norm_num at neg
