/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SharedBlankRatioEndpointBudget
import Mathlib.Tactic

open InformationTheory Set Real

-- Ratios from 1/8 to 7/8 and scales 3/4, 1, 1 give worst variance four.
example (x y z : ℝ) (xp : 0<x) (yp : 0<y) (zp : 0<z) (sum : x+y+z=1) :
    (∀ t∈Icc (1/8:ℝ) (7/8),(3/4)^2/x+t^2/y+(1-t)^2/z≤4) ↔
      x=3/8 ∧ y=5/16 ∧ z=5/16 := by
  have h := (shared_blank_ratio_endpoint_budget (3/4) 1 1 (1/8) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2 x y z xp yp zp sum
  have root : sqrt (25/64:ℝ)=5/8 := (sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr
    (by norm_num)
  convert h using 1 <;> norm_num [root]
