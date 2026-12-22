/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LeastPellSolutionsAt108109And110

open MetaMathlibExt

example (x y : ℤ) (hx : 0 < x) (hy : 0 < y) (h : x ^ 2 - 109 * y ^ 2 = 1) :
    15140424455100 ≤ y :=
  (least_pell_solutions_at_108_109_and_110.2.1.2.2.2 x y hx hy h).2
