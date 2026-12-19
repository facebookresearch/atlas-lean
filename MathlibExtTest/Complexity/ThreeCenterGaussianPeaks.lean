/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThreeCenterGaussianPeaks
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Complete the square for the two outer Gaussian densities to recover the actual
-- cosh factor of the three-component likelihood, before differentiating its log.
open Real in
example (a x k : ℝ) :
    (exp (-((x-a)^2)/2)+exp (-((x+a)^2)/2))/2+k*exp (-(a^2)/2)*exp (-(x^2)/2)=
      exp (-(a^2)/2)*exp (-(x^2)/2)*(k+cosh (a*x)) := by
  rw [cosh_eq]; have shift (s : ℝ) : exp (-((x-s)^2)/2)=exp (-(s^2)/2)*exp (-(x^2)/2)*exp (s*x) := by
    rw [←exp_add,←exp_add]; congr 1; ring
  rw [shift,show x+a=x-(-a) by ring,shift]; simp only [neg_sq,neg_mul]; ring

example : (-(1:ℚ)+(15/4)/(3+1)<0) ∧ 0< -(1:ℚ)+(15/4)*3^2/(4*(3^2-1)) := by norm_num
