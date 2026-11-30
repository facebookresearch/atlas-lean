/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.Cast.Order

/-! # Three-way similarity of finite feature profiles -/

open scoped BigOperators

@[expose] public section

namespace ThreeWaySimilarity

/-- **Three-way Czekanowski index.** For three nonnegative integer count profiles on a finite
feature set, take three halves of the sum of the pairwise overlaps minus the triple overlap,
divided by the total count. An overlap at one feature is the minimum of its counts; the score
is zero when the total count is zero.

Source: Weighill and Jacobson, *PLOS Computational Biology* 11 (2015), e1004079, Eq. (9). -/
def czekanowski {ι : Type*} [Fintype ι] (x y z : ι → ℕ) : ℚ :=
  (3 / 2) * (∑ i, ((min (x i) (y i) : ℚ) + (min (x i) (z i) : ℚ) +
    (min (y i) (z i) : ℚ) - (min (min (x i) (y i)) (z i) : ℚ))) /
      (∑ i, ((x i : ℚ) + (y i : ℚ) + (z i : ℚ)))

end ThreeWaySimilarity
