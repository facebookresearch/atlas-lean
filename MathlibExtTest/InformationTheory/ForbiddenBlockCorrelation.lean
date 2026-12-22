/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ForbiddenBlockCorrelation
import Mathlib.Tactic

open InformationTheory

-- For independent half and third marks, any positive residual variance on
-- the unmarked first block puts the squared correlation strictly below 1/6.
example (v : ℝ) (vp : 0<v) :
    let t := (1/2:ℝ)*(1-1/3)/(1-(1/2)*(1/3)); let u := (1-1/2:ℝ)*(1/3)/(1-(1/2)*(1/3))
    let V := fun m a b l r : ℝ => (1-m)*(l+a^2)+m*(r+b^2)-((1-m)*a+m*b)^2
    (-t*u)^2<(1/6)*V t 0 1 v 0*V u 0 1 0 0 := by
  intro t u V
  have h := forbidden_block_correlation (1/2) (1/3) (by constructor <;> norm_num)
    (by constructor <;> norm_num)
  have e := h.2.2.2.2 0 1 0 1 v 0 0 0 vp.le (by norm_num) (by norm_num) (by norm_num)
    (by norm_num; linarith only [vp]) (by norm_num)
  have lt := lt_of_le_of_ne e.1 (fun eq => vp.ne' ((e.2.mp eq).1))
  convert lt using 1 <;> norm_num [t,u,V]
