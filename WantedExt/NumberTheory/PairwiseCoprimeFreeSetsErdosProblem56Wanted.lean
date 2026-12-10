/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Sets without `k + 1` pairwise coprime integers (Erdős Problem 56)

Erdős Problem 56: let `N ≥ p_k`, where `p_k` is the `k`-th prime. Suppose `A ⊆ {1, …, N}` is such
that there are no `k + 1` elements of `A` which are relatively prime. An example is the set of all
multiples of the first `k` primes. Is this the largest such set?

This module re-exports the proved statement, and any definitions that moved with it, from
`MathlibExt.NumberTheory.PairwiseCoprimeFreeSetsErdosProblem56`, along with its other import
`Batteries.Util.ProofWanted`.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.PairwiseCoprimeFreeSetsErdosProblem56
