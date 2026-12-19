/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ExponentialHellingerSplit
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Recover the affinity from the exponential root densities on the half-line;
-- the positive parameters here are square roots of the clock rates.
open Real MeasureTheory Set in
example (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    (∫ t : ℝ in Ioi 0,(a*exp (-(a^2)*t/2))*(b*exp (-(b^2)*t/2)))=
      2*(a/b)/(1+(a/b)^2) := by
  have id t : (a*exp (-(a^2)*t/2))*(b*exp (-(b^2)*t/2))=
      (a*b)*exp ((-(a^2+b^2)/2)*t) := by
    rw [show (-(a^2+b^2)/2)*t= -(a^2)*t/2+ -(b^2)*t/2 by ring,exp_add]
    ring
  have neg : -(a^2+b^2)/2<0 := by linarith only [sq_pos_of_pos ha,sq_pos_of_pos hb]
  simp_rw [id]; rw [integral_const_mul,integral_exp_mul_Ioi neg, mul_zero,exp_zero]
  field_simp; ring
