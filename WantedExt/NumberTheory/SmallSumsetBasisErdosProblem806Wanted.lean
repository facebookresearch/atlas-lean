/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Small bases for sets of size `√n` (Erdős Problem 806)

Erdős Problem 806 (Erdős and Newman): let `A ⊆ {1, …, n}` with `|A| ≤ n^{1/2}`. Must there exist `B
⊂ ℤ` with `|B| = o(n^{1/2})` such that `A ⊆ B + B`?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Sqrt
public import MathlibExt.NumberTheory.SmallSumsetBasis

/-!
The statement and proof of Erdős Problem 806 are provided by the publicly imported
`MathlibExt.NumberTheory.SmallSumsetBasis` module under their original names.
-/
