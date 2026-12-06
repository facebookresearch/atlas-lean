/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.Convex.CenteredSimplex

@[expose] public section

open scoped BigOperators
open MathlibExt.Geometry.CenteredSimplex

namespace MathlibExt.Geometry.CenteredSimplexWanted

/-- The solid standard simplex in `Fin n → ℝ` consists of vectors with nonnegative
coordinates whose sum is at most one. Its centered dilation is its image under
`x i ↦ ((n : ℝ) + 1) * x i - 1`. Equivalently, a vector belongs to this image if and only if
all its coordinates are at least `-1` and their sum is at most one.

Source: [Ten Proofs, Ehrhart volume inequality comparator, lines 15–22]
(https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/F_EhrhartVolumeInequality.lean#L15-L22). -/
public theorem_wanted mem_centeredSimplex_iff (n : ℕ) (y : Fin n → ℝ) :
    y ∈ centeredSimplex n ↔ (∀ i, -1 ≤ y i) ∧ ∑ i, y i ≤ 1

end MathlibExt.Geometry.CenteredSimplexWanted
