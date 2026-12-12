/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.MinusculeCoefficientNormalLimit
import MathlibExt.Probability.Distributions.GaussianCdf
import Mathlib.Tactic.NormNum

/-! # Finite and limiting cumulative masses of the type-A minuscule coefficients -/

open MetaMathlibExt Polynomial Finset Filter Topology ProbabilityTheory

-- For row five, the stated standard deviation is 3/4. At x = 2/3 the cutoff is
-- exactly the integer 3: its coefficient 216 must be included in the numerator.
example : (∑ k ∈ (range 5).filter (fun k : ℕ => (k : ℝ) ≤
      5 / 2 + (2 / 3) * √((5 ^ 2 - 5 - 2) / (8 * (5 - 1)) : ℝ)),
      ((minusculePolynomialA 5).coeff k : ℝ)) /
      (((minusculePolynomialA 5).eval 1 : ℚ) : ℝ) = 59 / 64 := by
  have hs : √((5 ^ 2 - 5 - 2) / (8 * (5 - 1)) : ℝ) = 3 / 4 := by
    rw [show (5 ^ 2 - 5 - 2) / (8 * (5 - 1) : ℝ) = (3 / 4) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hs]
  norm_num [sum_filter, sum_range_succ, minusculePolynomialA,
    show Icc 1 (5 - 1 : ℕ) = {1, 2, 3, 4} by decide, coeff_C_mul_X_pow, coeff_X, Nat.choose]

-- Along the even rows, including the middle coefficient does not alter the limiting half-mass.
example : Tendsto (fun m : ℕ =>
    (∑ k ∈ (range (2 * m)).filter (fun k : ℕ => k ≤ m),
      ((minusculePolynomialA (2 * m)).coeff k : ℝ)) /
        (((minusculePolynomialA (2 * m)).eval 1 : ℚ) : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
  have grow : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    tendsto_atTop.mpr fun b => (eventually_ge_atTop b).mono fun m hm => by omega
  have h := (minusculePolynomialA_asymptotically_normal 0).comp grow
  simpa [Function.comp_def, cdf_gaussianReal_zero] using h
