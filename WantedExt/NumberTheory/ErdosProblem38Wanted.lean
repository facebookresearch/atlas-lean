/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Erdős Problem 38

There is a set `B ⊆ ℕ`, not a weak additive basis, such that for every `A ⊆ ℕ` and `N` some
`b ∈ B` makes `A ∪ (A + b)` have at least `(α + f α) * N` elements in `{1, …, N}`, where `f α > 0`
depends only on the Schnirelmann density `α` of `A` (for `0 < α < 1`).

This module re-exports the statement and its proof from `MathlibExt.NumberTheory.ErdosProblem38`,
along with its other import `Batteries.Util.ProofWanted`.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.ErdosProblem38
