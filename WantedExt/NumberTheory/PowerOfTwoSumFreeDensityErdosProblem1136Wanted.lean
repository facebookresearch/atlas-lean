/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Dense sets with no sum a power of two (Erdős Problem 1136)

Erdős Problem 1136: does there exist `A ⊆ ℕ` with lower density `> 1/3` such that `a + b ≠ 2^k` for
all `a, b ∈ A` and `k ≥ 0`?

This module re-exports the proved statement, and the definitions that moved with it, from
`MathlibExt.NumberTheory.PowerOfTwoSumFreeDensityErdosProblem1136`, along with its other imports
`Batteries.Util.ProofWanted` and `MathlibExt.Data.Set.Density`.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Data.Set.Density
public import MathlibExt.NumberTheory.PowerOfTwoSumFreeDensityErdosProblem1136
