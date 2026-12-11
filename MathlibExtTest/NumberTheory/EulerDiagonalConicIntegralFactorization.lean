/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EulerDiagonalConicIntegralFactorization

open MetaMathlibExt

example (u v w : ℤ) (h : u ^ 2 + v ^ 2 = 2 * w ^ 2) :
    (2 * w - (u + v)) * (2 * w + (u + v)) = (u - v) ^ 2 := by
  simpa using (euler_diagonal_conic_integral_factorization 1 2 1 1 1 (by decide)
    (by decide)).2 u v w (by simpa using h)
