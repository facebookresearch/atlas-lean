/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TwoStratumValidationDeterminant
import Mathlib.Tactic

open InformationTheory

-- Screening exactly equal fractions in equally sized strata makes the Jacobian
-- singular, irrespective of the two distinct positive validation costs.
example (u : ℝ) (hu : u ∈ Set.Ioo 0 1) :
    let m := fun x y : ℝ => (1/2)*x+(1-1/2)*y
    let S := fun x y : ℝ => (1/2)*x/m x y
    let T := fun x y : ℝ => (1-1/2)*(1-y)/(1-m x y)
    deriv (fun x => S x u) u * deriv (fun y => T u y) u -
      deriv (fun y => S u y) u * deriv (fun x => T x u) u=0 := by
  intro m S T
  have h := (two_stratum_validation_determinant (1/2) u u 2 3
    (by constructor <;> norm_num) hu hu (by norm_num) (by norm_num)).1
  simpa only [sub_self,mul_zero,zero_div] using h
