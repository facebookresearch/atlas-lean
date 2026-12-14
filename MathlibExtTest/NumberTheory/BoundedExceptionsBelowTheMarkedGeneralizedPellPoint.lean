/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BoundedExceptionsBelowTheMarkedGeneralizedPellPoint

open MetaMathlibExt

example (x y : ℕ) (hy : 0 < y) (h : y < 70) :
    x ^ 2 = (4 * 70 ^ 2 + 2) * y ^ 2 + (2 * 70 ^ 2 + 1) ↔
      (x = 297 ∧ y = 2) ∨ (x = 1683 ∧ y = 12) := by
  simpa using bounded_exceptions_below_the_marked_generalized_pell_point.2 70 x y
    (by decide) (by decide) hy h
