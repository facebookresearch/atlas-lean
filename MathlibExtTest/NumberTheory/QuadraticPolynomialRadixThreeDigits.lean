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
