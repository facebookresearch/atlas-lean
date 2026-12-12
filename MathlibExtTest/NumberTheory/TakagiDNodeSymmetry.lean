/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TakagiDNodeSymmetry

/-! # Tests for the symmetry of the divide-and-conquer D-node counts -/

open MetaMathlibExt

-- `k = 2`, `r = 1`: `δ(7) = δ(5) = 2`, with the values computed directly.
example : dcDNodes (2 ^ (2 + 1) - 1) = dcDNodes (2 ^ 2 + 1) ∧ dcDNodes 7 = 2 :=
  ⟨dcDNodes_two_pow_succ_sub 2 1 (by decide), dcDNodes_small.2.2.2.2.2⟩

-- Endpoints `r = 0` and `r = 2 ^ k`.
example : dcDNodes (2 ^ (3 + 1) - 0) = dcDNodes (2 ^ 3 + 0) :=
  dcDNodes_two_pow_succ_sub 3 0 (by decide)

example : dcDNodes (2 ^ (3 + 1) - 2 ^ 3) = dcDNodes (2 ^ 3 + 2 ^ 3) :=
  dcDNodes_two_pow_succ_sub 3 (2 ^ 3) le_rfl

-- The mirror pair `r = 3`, `k = 2`: `δ(5) = δ(7)`.
example : dcDNodes (2 ^ (2 + 1) - 3) = dcDNodes (2 ^ 2 + 3) :=
  dcDNodes_two_pow_succ_sub 2 3 (by decide)
