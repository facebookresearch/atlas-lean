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

This module re-exports the proved statement, and any definitions that moved with it, from
`MathlibExt.NumberTheory.AbundantNonCoveringDivisorsErdosProblem277`, along with its other
imports.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.AbundantNonCoveringDivisorsErdosProblem277
