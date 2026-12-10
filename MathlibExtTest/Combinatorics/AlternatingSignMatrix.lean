/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.AlternatingSignMatrix

/-! # Tests for the alternating sign matrix theorem -/

open MathlibExt.Combinatorics.AlternatingSignMatrixWanted.Combinatorics.AlternatingSignMatrix

-- The Robbins numbers 1, 1, 2, 7, 42.
example : robbinsProduct 0 = 1 := by
  norm_num [robbinsProduct]

example : robbinsProduct 1 = 1 := by
  norm_num [robbinsProduct, Finset.prod_range_succ, Nat.factorial]

example : robbinsProduct 2 = 2 := by
  norm_num [robbinsProduct, Finset.prod_range_succ, Nat.factorial]

example : robbinsProduct 3 = 7 := by
  norm_num [robbinsProduct, Finset.prod_range_succ, Nat.factorial]

example : robbinsProduct 4 = 42 := by
  norm_num [robbinsProduct, Finset.prod_range_succ, Nat.factorial]

-- There are seven `3 × 3` alternating sign matrices.
example : Nat.card (ASMatrix 3) = 7 := by
  have h := alternating_sign_matrix_count 3
  have h3 : robbinsProduct 3 = 7 := by
    norm_num [robbinsProduct, Finset.prod_range_succ, Nat.factorial]
  exact_mod_cast h.trans h3

-- There are forty-two `4 × 4` alternating sign matrices.
example : Nat.card (ASMatrix 4) = 42 := by
  have h := alternating_sign_matrix_count 4
  have h4 : robbinsProduct 4 = 42 := by
    norm_num [robbinsProduct, Finset.prod_range_succ, Nat.factorial]
  exact_mod_cast h.trans h4
