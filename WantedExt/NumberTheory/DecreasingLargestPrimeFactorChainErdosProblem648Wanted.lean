/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Increasing integers with decreasing largest prime factors (Erdős Problem 648)

Erdős Problem 648: let `g(n)` denote the largest `t` such that there exist integers `2 ≤ a₁ < a₂ < ⋯
< a_t < n` with `P(a₁) > P(a₂) > ⋯ > P(a_t)`, where `P(m)` is the greatest prime factor of `m`.
Estimate `g(n)`.

This module re-exports the proved statement, together with the definitions that moved with it, from
`MathlibExt.NumberTheory.DecreasingLargestPrimeFactorChainErdosProblem648`, along with its other
imports.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.DecreasingLargestPrimeFactorChainErdosProblem648
