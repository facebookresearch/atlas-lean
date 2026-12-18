/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.BoundedSubsetSumsInverseNonnegative

/-! # Exceptional minimizers for bounded subset sums -/

namespace MathlibExtTest.BoundedSubsetSumsInverseNonnegative

open MetaMathlibExt Finset
open scoped Pointwise

-- The gaps 2, 3, 2 need not all agree: both small exceptions really occur.
example : boundedSubsetSums 1 1 ({2, 5, 7} : Finset ℤ) = {2, 5, 7, 9, 12} := by decide

example : boundedSubsetSums 2 1 ({0, 2, 5, 7} : Finset ℤ) = {2, 5, 7, 9, 12, 14} := by decide

-- The scalar acts on each element; this is not the interval's repeated sumset.
example : (2 : ℤ) • Icc 1 (4 : ℤ) = {2, 4, 6, 8} := by decide

-- With the same cardinality four but *without* zero, equality forces a scaled interval.
example (A : Finset ℤ) (size : A.card = 4) (pos : ∀ x ∈ A, 0 < x)
    (extremal : (boundedSubsetSums 2 1 A).card = 7) :
    ∃ d : ℤ, 0 < d ∧ A = d • Icc 1 (4 : ℤ) := by
  apply ((boundedSubsetSums_inverse_of_nonneg A 4 2 1 (by decide) size (by decide)
    (by decide) (by decide) (by decide)).1 pos ?_).1 (by decide)
  rw [extremal]; decide

-- With zero, the four-element equality case instead gives the additive relation, even at β = 0.
example (A : Finset ℤ) (size : A.card = 4) (nonneg : ∀ x ∈ A, 0 ≤ x) (zero : 0 ∈ A)
    (extremal : (boundedSubsetSums 2 0 A).card = 6) :
    ∃ x y : ℤ, 0 < x ∧ x < y ∧ A = {0, x, y, x + y} := by
  apply ((boundedSubsetSums_inverse_of_nonneg A 4 2 0 (by decide) size (by decide)
    (by decide) (by decide) (by decide)).2 nonneg zero ?_).2.2 rfl
  rw [extremal]; decide

end MathlibExtTest.BoundedSubsetSumsInverseNonnegative
