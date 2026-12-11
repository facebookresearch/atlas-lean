/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Complex.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

open Complex Set
open scoped Nat

-- The complex normalization also agrees with the existing real sinc at the removable point.
example (x : ℝ) : Complex.sinc (x : ℂ) = (Real.sinc x : ℂ) := by
  by_cases hx : x = 0
  · subst x; simp [Complex.sinc, Real.sinc_zero]
  · simp [Complex.sinc, Real.sinc_of_ne_zero hx, hx]

-- Analyticity includes the origin, not just the punctured plane.
example : AnalyticAt ℂ Complex.sinc 0 := sinc_entire_and_maclaurin.1 0 (mem_univ _)

-- At the imaginary unit the alternating signs of the even series cancel.
example : HasSum (fun n : ℕ => (1 : ℂ) / (2 * n + 1)!) (Complex.sinc I) := by
  refine (sinc_entire_and_maclaurin.2 I).congr_fun fun n => ?_
  rw [pow_mul, I_sq, ← mul_pow]
  simp

-- The real-axis value at zero is one, but the second complex derivative there is negative.
example : Complex.sinc 0 = 1 ∧ iteratedDeriv 2 Complex.sinc 0 = -1 / 3 ∧
    iteratedDeriv 5 Complex.sinc 0 = 0 := by
  refine ⟨by simp [Complex.sinc], ?_, (iteratedDeriv_sinc_zero 2).2⟩
  have h := (iteratedDeriv_sinc_zero 1).1
  norm_num at h ⊢
  exact h
