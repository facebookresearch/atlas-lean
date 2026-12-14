/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ReciprocalLagLiftResolution
import Mathlib.Tactic

open InformationTheory

-- Only baseline odds one give the limiting two-unit separation for these two products.
example (s : ℝ) (ps : 0 < s) (ne : s ≠ 1) :
    let read := fun x y a : ℝ => (1-x)*(1-y)/(((1+a*x*y)/(1+a))/
      (((1+a*x)/(1+a))*((1+a*y)/(1+a)))-1)
    max |read (1/3) (1/2) (s+2)-read (1/3) (1/2) s|
      |read (2/3) (3/4) (s+2)-read (2/3) (3/4) s| ≠ 1/3 := by
  have h := @reciprocal_lag_lift_resolution (1/3) (1/2) (2/3) (3/4) 2
    (by constructor <;> norm_num) (by constructor <;> norm_num)
    (by constructor <;> norm_num) (by constructor <;> norm_num) (by norm_num) (by norm_num)
  dsimp only; intro e
  have eq := (h.2.2 s ps).2.1.mp (by convert e using 1; norm_num)
  norm_num at eq; exact ne eq
