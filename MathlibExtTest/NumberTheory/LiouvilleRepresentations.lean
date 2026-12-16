/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LiouvilleRepresentations

-- The product clause applies to negative targets as well as to positive ones.
example : ∃ u v : ℝ, Liouville u ∧ Liouville v ∧ (-1 : ℝ) = u * v :=
  (Liouville.exists_sum_and_product (-1) (by norm_num)).2

example : ∃ x y : ℝ, Liouville x ∧ Liouville y ∧ (1 : ℝ) = x + y :=
  (Liouville.exists_sum_and_product 1 one_ne_zero).1
