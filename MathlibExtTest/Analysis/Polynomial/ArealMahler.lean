/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Polynomial.ArealMahler
import Mathlib.Tactic.NormNum

namespace ArealMahlerTest
open Polynomial Real

-- A nonmonic polynomial with a double root at 0, a boundary root, and an exterior root:
-- only the two zero roots contribute to the exponential, whereas the exterior root contributes
-- to the classical Mahler measure.
example : let p : ℂ[X] := C 3 * (X ^ 2 * (X - C Complex.I) * (X - C 2))
    p.mahlerMeasure = 6 ∧ p.arealMahlerMeasure = 6 * exp (-1) := by
  let p : ℂ[X] := C 3 * (X ^ 2 * (X - C Complex.I) * (X - C 2))
  have pn : p ≠ 0 := mul_ne_zero (C_ne_zero.mpr (by norm_num))
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ X_ne_zero) (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _))
  have mx : (X : ℂ[X]).mahlerMeasure = 1 := by simpa using mahlerMeasure_X_sub_C (0 : ℂ)
  have mm : p.mahlerMeasure = 6 := by norm_num [p, pow_two, mahlerMeasure_mul, mx]
  refine ⟨mm, ?_⟩; change p.arealMahlerMeasure = _
  rw [pritsker_arealMahlerMeasure p pn, mm]
  simp [p, roots_mul, X_sub_C_ne_zero, X_ne_zero, Multiset.filter_singleton, pow_two]

-- A nonzero interior root has a different correction from a root at zero.
example : (X - C (1 / 2 : ℂ)).arealMahlerMeasure = exp (-3 / 8) := by
  rw [pritsker_arealMahlerMeasure _ (X_sub_C_ne_zero _), mahlerMeasure_X_sub_C, roots_X_sub_C]
  norm_num [Multiset.filter_singleton, norm_div]

-- Recover the unnormalized Lebesgue integral, which checks the disk and the factor of π.
example : (∫ z : ℂ in Metric.ball 0 1, log ‖z‖) = -π / 2 := by
  have h := pritsker_arealMahlerMeasure (X : ℂ[X]) X_ne_zero
  have mx : (X : ℂ[X]).mahlerMeasure = 1 := by simpa using mahlerMeasure_X_sub_C (0 : ℂ)
  simp [arealMahlerMeasure, mx, X_ne_zero, Multiset.filter_singleton] at h
  field_simp [pi_ne_zero] at h ⊢; linarith

-- The zero polynomial is not a disguised integral of Lean's log 0 = 0.
example : (0 : ℂ[X]).arealMahlerMeasure = 0 := by simp [arealMahlerMeasure]

end ArealMahlerTest
