/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LaurentCubicTameNormalClosure
import Mathlib.Tactic

#print axioms MetaMathlibExt.laurent_cubic_radical_normal_closure_contains_unramified_quadratic

-- The defining equation for the constant used in the splitting field has a complex solution.
example : ∃ ζ : ℂ, ζ ^ 2 + ζ + 1 = 0 := by
  refine ⟨⟨-1/2, Real.sqrt 3/2⟩, ?_⟩
  apply Complex.ext <;> simp only [pow_two, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
