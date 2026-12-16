/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.MarkovCoefficient

example (x y z : ℤ) (h : x ^ 2 + y ^ 2 + z ^ 2 = 2 * x * y * z) : x = 0 :=
  ((Int.markov_eq_iff_eq_zero (by decide) (by decide) (by decide) x y z).mp h).1

-- Both excluded coefficients admit nonzero triples, including triples with negative entries.
example : (-3 : ℤ) ^ 2 + (-3) ^ 2 + 3 ^ 2 = 1 * (-3) * (-3) * 3 := by decide
example : (1 : ℤ) ^ 2 + 1 ^ 2 + 1 ^ 2 = 3 * 1 * 1 * 1 := by decide
