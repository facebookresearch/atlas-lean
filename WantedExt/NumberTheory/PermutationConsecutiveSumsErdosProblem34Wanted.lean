/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Distinct consecutive sums of permutations (Erdős Problem 34)

Erdős Problem 34: for a permutation `π` of `{1, …, n}` let `S(π)` be the number of distinct sums
`∑_{u ≤ i ≤ v} π(i)`. Is `S(π) = o(n²)` for all `π ∈ S_n`?
-/

module

public import MathlibExt.NumberTheory.PermutationConsecutiveSums
