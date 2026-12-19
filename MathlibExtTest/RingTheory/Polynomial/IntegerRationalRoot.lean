/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Polynomial.IntegerRationalRoot
import Mathlib.Tactic.ComputeDegree

/-!
# Tests for rational roots of integer polynomials

The root `1/2` of `2X - 1` satisfies the two divisibilities, and a rational root `c/d` of
`X³ - X - 1` in lowest terms has `c ∣ -1` and `d ∣ 1`.
-/

namespace MathlibExtTest.RingTheory.Polynomial.IntegerRationalRoot

open MetaMathlibExt _root_.Polynomial

example : (1 : ℤ) ∣ (C 2 * X - C 1 : ℤ[X]).coeff 0 ∧
    (2 : ℤ) ∣ (C 2 * X - C 1 : ℤ[X]).leadingCoeff :=
  int_rational_root_theorem _ 1 2 (by norm_num) (by norm_num) (by
    rw [map_sub, map_mul, aeval_C, aeval_C, aeval_X]
    norm_num)

example (c d : ℤ) (hd : d ≠ 0) (hcd : Int.gcd c d = 1)
    (h : aeval ((c : ℚ) / d) (X ^ 3 - X - 1 : ℤ[X]) = 0) : c ∣ -1 ∧ d ∣ 1 := by
  have hlead : (X ^ 3 - X - 1 : ℤ[X]).leadingCoeff = 1 := by
    have hm : (X ^ 3 - X - 1 : ℤ[X]).Monic := by monicity!
    exact hm.leadingCoeff
  have := int_rational_root_theorem _ c d hd hcd h
  rw [hlead] at this
  simpa using this

end MathlibExtTest.RingTheory.Polynomial.IntegerRationalRoot
