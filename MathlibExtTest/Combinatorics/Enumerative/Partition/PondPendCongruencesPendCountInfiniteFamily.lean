/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesPendCountInfiniteFamily

/-!
# Tests for the infinite family of PEND congruences modulo three

The cases `α = 1` and `α = 2` give the progressions `27 * n + 19` and `243 * n + 172`.

Statements from James A. Sellers, *Elementary Proofs of Congruences for POND and PEND
Partitions*, Journal of Integer Sequences 27 (2024), Article 24.4.7 (arXiv:2308.09999).
-/

@[expose] public section

namespace MathlibExtTest.Combinatorics.Enumerative.Partition
namespace PondPendCongruencesPendCountInfiniteFamily

example (n : ℕ) : MetaMathlibExt.pendCount (27 * n + 19) ≡ 0 [MOD 3] := by
  simpa using MetaMathlibExt.pendCount_infinite_family 1 n (by decide)

example (n : ℕ) : MetaMathlibExt.pendCount (243 * n + 172) ≡ 0 [MOD 3] := by
  simpa using MetaMathlibExt.pendCount_infinite_family 2 n (by decide)

end PondPendCongruencesPendCountInfiniteFamily
end MathlibExtTest.Combinatorics.Enumerative.Partition
