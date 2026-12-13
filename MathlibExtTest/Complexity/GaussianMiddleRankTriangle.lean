/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianMiddleRankTriangle
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Compare the middle share from the forward Gaussian sign-disagreement formula
-- with the inverse angle coordinate, using the actual variances of two differences.
open Real in
example (a b c : ℝ) (pa : 0<a) (pb : 0<b) (pc : 0<c) :
    let s := sqrt ((a+b)*(a+c)); let d := sqrt (a*b+b*c+c*a)
    arccos (a/s)=π/2-arctan (a/d) := by
  intro s d; have ps : 0<s := sqrt_pos.mpr (mul_pos (add_pos pa pb) (add_pos pa pc))
  have pd : 0<d := sqrt_pos.mpr (by positivity)
  have ss : s^2=(a+b)*(a+c) := sq_sqrt (by positivity)
  have dd : d^2=a*b+b*c+c*a := sq_sqrt (by positivity)
  have eq : 1-(a/s)^2=(d/s)^2 := by field_simp; linear_combination ss-dd
  rw [arccos_eq_arctan (div_pos pa ps),eq,sqrt_sq (div_pos pd ps).le,
    show d/s/(a/s)=(a/d)⁻¹ by field_simp,arctan_inv_of_pos (div_pos pa pd)]
