/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TransverseGeometricMedianBias
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example (x y : ℝ) :
    let F := fun u v : ℝ => (1-3/8)/2*(sqrt ((u-4)^2+v^2)+sqrt ((u+4)^2+v^2))+
      (3/8)*sqrt (u^2+(v+8)^2)
    (∀ u v, F x y ≤ F u v) ↔ x=0 ∧ y= -3 := by
  intro F
  have th := transverse_geometric_median_bias 4 (3/8) (-8) (by norm_num)
    (by norm_num [Set.mem_Ioo]) x y
  have h : sqrt (1-2*(3/8:ℝ))=1/2 := (sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr
    (by norm_num)
  have clip : max (-(4*(3/8:ℝ)/(1/2))) (min (-8) (4*(3/8)/(1/2)))= -3 := by norm_num
  simpa only [F,h,clip,sub_neg_eq_add] using th
