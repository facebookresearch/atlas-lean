/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Equal interval sums in sequences with bounded gaps (Erdős Problem 1213)

Erdős Problem 1213: for `a, K ≥ 1`, is there `f(a, K)` such that every integer sequence `a = a₁ < ⋯
< aₛ` with gaps at most `K` and `aₛ > f(a, K)` has two distinct intervals of indices with equal
sums?

This module re-exports the proved statement, and the definitions that moved with it, from
`MathlibExt.NumberTheory.BoundedGapEqualIntervalSumsErdosProblem1213`, along with its other import
`Batteries.Util.ProofWanted`.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.BoundedGapEqualIntervalSumsErdosProblem1213
