/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticPolynomialRadixThreeDigits

open MetaMathlibExt Polynomial

example : ((X : ℝ[X]) ^ 5 + X ^ 2 - 2) %ₘ (X ^ 2 + 1) = X - 3 :=
  quadratic_polynomial_radix_three_digits.2.1

-- The last division has zero quotient, so the expansion stops after three digits.
example : (X : ℝ[X]) /ₘ (X ^ 2 + 1) = 0 :=
  quadratic_polynomial_radix_three_digits.2.2.2.2.1

-- Any three digits of degree less than two that expand to the quintic have top digit `X`.
example (u v w : ℝ[X]) (hu : u.degree < 2) (hv : v.degree < 2) (hw : w.degree < 2)
    (h : (X : ℝ[X]) ^ 5 + X ^ 2 - 2 = u + (X ^ 2 + 1) * v + (X ^ 2 + 1) ^ 2 * w) : w = X :=
  ((quadratic_polynomial_radix_three_digits.2.2.2.2.2.2 u v w hu hv hw).1 h).2.2
