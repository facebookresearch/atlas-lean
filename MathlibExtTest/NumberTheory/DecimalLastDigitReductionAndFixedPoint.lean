/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DecimalLastDigitReductionAndFixedPoint

open MetaMathlibExt

example (n : ℤ) (h : 130 ≤ n) : |n / 10 + 4 * (n % 10)| < n :=
  decimal_last_digit_reduction_and_fixed_point.2.1 13 4 n (by decide) (by decide) h
