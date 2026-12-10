/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Enumerative.Partition.ExtremalDiagonalSequences
public import MathlibExt.Combinatorics.Enumerative.Partition.VnArrangementCount
public import MathlibExt.Combinatorics.Enumerative.Partition.VnArrangementCountConsecutive
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Int.Interval
public import MathlibExt.Combinatorics.Enumerative.Partition.DiagonalMaxPartitionSpec
public import MathlibExt.Combinatorics.Enumerative.Partition.DiagonalSequencesCardDiagonalClassOfTruncate
public import MathlibExt.Combinatorics.Enumerative.Partition.DiagonalSequencesExistsUniqueDiagonalNormalForm
public import MathlibExt.Combinatorics.Enumerative.Partition.DiagonalSequencesDiagonalClassClassificationCardLeThree
public import MathlibExt.Combinatorics.Enumerative.Partition.DiagonalSequencesCardDiagonalClassFilterCardPartsEqOfLt

/-!
# Diagonal sequences of integer partitions

Statements from Michael Neubauer and Harmony Vargas, *Diagonal Sequences of Integer
Partitions*, INTEGERS 25 (2025), Article A60 (arXiv:2412.06856).

For a partition `α = (α₁ ≥ α₂ ≥ ⋯ ≥ α_t)` the diagonal sequence is `δ(α) = (d_k)_{k ≥ 1}` with
`d_k = |{i | 1 ≤ i ≤ k, α_i + i - 1 ≥ k}|`, the number of cells of the Young diagram on the
`k`-th upper-right to lower-left diagonal. Partitions are `Nat.Partition n`; a diagonal sequence
is a function `ℕ → ℕ` with the paper's indexing `d_1, d_2, …` and the value `0` at index `0`.
`[d]` is the set of partitions with diagonal sequence `d`. The definitions follow the arXiv
version of the paper (Definition (1.1), Proposition 2.3, Section 4).
-/

namespace MetaMathlibExt

@[expose] public section

end

end MetaMathlibExt
