/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Concentration of subset sums (Erdős Problem 362)

Erdős Problem 362: for a finite set `A ⊆ ℕ` of size `N` and fixed `t`, are there `≪ 2^N / N^{3/2}`
sets `S ⊆ A` with `∑_{n ∈ S} n = t`? If also `|S| = l` is fixed, is the number `≪ 2^N / N^2`,
uniformly in `l` and `t`?

This module re-exports the proved statement from
`MathlibExt.Combinatorics.SubsetSumConcentrationErdosProblem362FixedSizeSubsetSumCountBoundHolds`,
along with its other imports `Batteries.Util.ProofWanted` and
`MathlibExt.Combinatorics.SubsetSumConcentrationErdosProblem362`.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.SubsetSumConcentrationErdosProblem362
public import MathlibExt.Combinatorics.SubsetSumConcentrationErdosProblem362FixedSizeSubsetSumCountBoundHolds

/-!
Source: T. F. Bloom, Erdős Problems, Problem #362, https://www.erdosproblems.com/362 (status PROVED
(LEAN)). UnsolvedMath record UM-30006838 (`EP-362`), dataset ulamai/UnsolvedMath v1.8.0.

The implied constants are absolute (uniform in `A`, `t` and `l`); `A` is nonempty so that the powers
of `N` are positive. `A` may contain `0`, which at most doubles the counts. Each question is a
separate target. Compared with the formal-conjectures statement `ErdosProblems/362.lean`
(equivalent; no code imported).
-/
