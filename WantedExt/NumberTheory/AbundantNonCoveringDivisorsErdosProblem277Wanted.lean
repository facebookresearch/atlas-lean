/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Abundant numbers whose divisors carry no covering system (Erdős Problem 277)

Erdős Problem 277: is it true that for every `c` there is `n` with `σ(n) > c n` but no covering
system whose moduli are distinct divisors of `n` greater than `1`?

This module re-exports the proved statement from
`MathlibExt.NumberTheory.AbundantNonCoveringDivisorsErdosProblem277`, along with its other import
`Batteries.Util.ProofWanted`.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.AbundantNonCoveringDivisorsErdosProblem277

/-!
Source: T. F. Bloom, Erdős Problems, Problem #277, https://www.erdosproblems.com/277 (status PROVED
(LEAN)). UnsolvedMath record UM-30006802 (`EP-277`), dataset ulamai/UnsolvedMath v1.8.0.

A covering system with distinct moduli among the divisors `d > 1` of `n` exists exactly when some
choice of one class `a d (mod d)` for every such `d` covers `ℤ` (extra congruences only help), so
the negation is stated for all choices `a`. `σ = ArithmeticFunction.sigma 1`. Compared with the
formal-conjectures statement `ErdosProblems/277.lean` (equivalent, via strict covering systems; no
code imported).
-/
