/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Equal prime multiples in dense sets (Erdős Problem 537)

Erdős Problem 537: for `ε > 0` and large `N`, must every `A ⊆ {1, …, N}` with `|A| ≥ ε N` contain
`a₁, a₂, a₃` with `a₁ p₁ = a₂ p₂ = a₃ p₃` for distinct primes `p₁, p₂, p₃`?

This module re-exports the proved statement, and any definitions that moved with it, from
`MathlibExt.NumberTheory.PrimeMultipleTripleDenseSetErdosProblem537`, along with its other import
`Batteries.Util.ProofWanted`.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.PrimeMultipleTripleDenseSetErdosProblem537
