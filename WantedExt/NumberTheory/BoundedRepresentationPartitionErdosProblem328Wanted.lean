/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Splitting sets with bounded representation counts (Erdős Problem 328)

Erdős Problem 328 (Erdős and Newman): suppose `A ⊆ ℕ` and `C > 0` satisfy `1_A ∗ 1_A(n) ≤ C` for all
`n`. Can `A` be partitioned into `t = t(C)` sets `A_i` with `1_{A_i} ∗ 1_{A_i}(n) < C` for all `i`
and `n`?

This module re-exports the proved statement, and the definitions that moved with it, from
`MathlibExt.NumberTheory.BoundedRepresentationPartitionErdosProblem328`, along with its other
import `Batteries.Util.ProofWanted`.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.BoundedRepresentationPartitionErdosProblem328
