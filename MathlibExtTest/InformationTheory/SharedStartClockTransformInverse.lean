/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SharedStartClockTransformInverse
import Mathlib.Tactic

open InformationTheory Real

-- At discount one, reciprocal readings 4, 3 and 8/3 require delay factor 1/2
-- and labeled clock rates 1 and 2. Here x is the reciprocal of that factor.
example (x a b : ℝ) (hz : 1≤x) (ap : 0<a) (bp : 0<b)
    (u : x*(1+1/a)=4) (v : x*(1+1/b)=3) (w : x*(1+1/(a+b))=8/3) :
    x=2 ∧ a=1 ∧ b=2 := by
  have h := ((shared_start_clock_transform_inverse 1 4 3 (8/3) (by norm_num) (by norm_num)
    (by norm_num)).1 x a b).mp ⟨hz,ap,bp,u,v,w⟩
  convert h.2 using 1 <;> norm_num [Real.sqrt_div]
