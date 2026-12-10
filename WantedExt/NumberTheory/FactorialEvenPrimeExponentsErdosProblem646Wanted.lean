/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Even prime exponents in `n!` (Erdős Problem 646)

Erdős Problem 646 (Erdős and Graham): let `p₁, …, p_k` be distinct primes. Are there infinitely many
`n` such that `n!` is divisible by an even power of each of the `p_i`?

This module re-exports the proved statement, and any definitions that moved with it, from
`MathlibExt.NumberTheory.FactorialEvenPrimeExponentsErdosProblem646`, along with its other import
`Batteries.Util.ProofWanted`.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.FactorialEvenPrimeExponentsErdosProblem646
