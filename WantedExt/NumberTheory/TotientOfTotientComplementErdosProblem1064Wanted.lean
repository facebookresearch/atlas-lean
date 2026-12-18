/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Comparing `φ(n)` with `φ(n - φ(n))` (Erdős Problem 1064)

Erdős Problem 1064 asks to prove that `φ(n) > φ(n - φ(n))` for almost all `n`, but that
`φ(n) < φ(n - φ(n))` for infinitely many `n`.

This module re-exports the proved statement, and any definitions that moved with it, from
`MathlibExt.NumberTheory.TotientOfTotientComplementErdosProblem1064`, along with its other imports
`Batteries.Util.ProofWanted` and `MathlibExt.NumberTheory.TotientOfTotientComplement`.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.TotientOfTotientComplement
public import MathlibExt.NumberTheory.TotientOfTotientComplementErdosProblem1064
