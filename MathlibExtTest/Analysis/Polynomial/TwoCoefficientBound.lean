/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Polynomial.TwoCoefficientBound
import Mathlib.Topology.ContinuousMap.Polynomial
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace TwoCoefficientBoundTest
open Polynomial Real
local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

-- Neither selected coefficient is an endpoint: the degree is 5, L=1, M=4.
example : let p : ℂ[X] := 1 + C (2 * Complex.I) * X + C 3 * X ^ 4 + X ^ 5
    5 ≤ ‖p.toAddCircle‖ := by
  let p : ℂ[X] := 1 + C (2 * Complex.I) * X + C 3 * X ^ 4 + X ^ 5
  have deg : p.natDegree = 5 := by dsimp [p]; compute_degree <;> norm_num
  have h := two_coeff_norm_le_circleMax p (L := 1) (M := 4) (by decide) (by omega) (by omega)
  simpa [p, coeff_add, coeff_one, coeff_C_mul, coeff_X, coeff_X_pow, norm_mul,
    show (2 : ℝ) + 3 = 5 by norm_num] using h

-- Sharpness also holds for close exponents that would not isolate coefficients of a dense input.
example : ‖(monomial 4 Complex.I + monomial 5 (-1 : ℂ)).toAddCircle‖ = 2 := by
  simpa [one_add_one_eq_two] using circleMax_binomial Complex.I (-1) (L := 4) (M := 5) (by decide)

-- Replacing strict separation by equality can fail: |a₀|+|a₁|=3 but the maximum is at most √8.
example : let p : ℂ[X] := 1 + C 2 * X - X ^ 2
    ‖p.toAddCircle‖ < ‖p.coeff 0‖ + ‖p.coeff 1‖ := by
  let p : ℂ[X] := 1 + C 2 * X - X ^ 2
  have upper : ‖p.toAddCircle‖ ≤ √8 := by
    apply (ContinuousMap.norm_le _ (sqrt_nonneg _)).mpr; intro x
    let z : ℂ := x.toCircle
    have hz : ‖z‖ = 1 := Circle.norm_coe _
    have e : p.toAddCircle x = 1 + 2 * z - z ^ 2 := by simp [p, z, toAddCircle]
    rw [e]; apply (sq_le_sq₀ (norm_nonneg _) (sqrt_nonneg _)).mp; rw [sq_sqrt (by norm_num)]
    have u : z.re * z.re + z.im * z.im = 1 := by
      have h := Complex.sq_norm z; rw [hz, one_pow, Complex.normSq_apply] at h; linarith
    have h := Complex.sq_norm (1 + 2 * z - z ^ 2)
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, show (2 : ℂ).re = 2 by norm_num,
      show (2 : ℂ).im = 0 by norm_num, pow_two, Complex.mul_re, Complex.mul_im] at h
    rw [pow_two z]; nlinarith [sq_nonneg z.re, congrArg (fun t : ℝ ↦ t * t) u,
      congrArg (fun t : ℝ ↦ t * z.re) u]
  apply upper.trans_lt; norm_num [p, coeff_sub, coeff_add, coeff_X_pow, coeff_one, coeff_C_mul,
    coeff_X]; nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]

end TwoCoefficientBoundTest
