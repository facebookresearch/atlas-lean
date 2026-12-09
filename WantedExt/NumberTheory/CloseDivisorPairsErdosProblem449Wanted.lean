/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Pairs of close divisors (Erdős Problem 449)

Erdős Problem 449: let `r(n)` count the pairs of divisors `d₁ < d₂ < 2d₁` of `n`. Is it true that
for every `ε > 0`, `r(n) < ε τ(n)` for almost all `n`?

This module re-exports the proved statement, together with the definitions that moved with it, from
`MathlibExt.NumberTheory.CloseDivisorPairsErdosProblem449`, along with its other imports
`Batteries.Util.ProofWanted` and `MathlibExt.Data.Set.Density`.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Data.Set.Density
public import MathlibExt.NumberTheory.CloseDivisorPairsErdosProblem449
