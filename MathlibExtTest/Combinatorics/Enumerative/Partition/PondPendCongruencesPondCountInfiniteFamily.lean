/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesPondCountInfiniteFamily

/-!
# Tests for the infinite family of POND congruences

Concrete positive indices and the first two progressions exercise the family theorem.

## References

James A. Sellers, *Elementary Proofs of Congruences for POND and PEND
Partitions*, Journal of Integer Sequences 27 (2024), Article 24.4.7 (arXiv:2308.09999).
-/

namespace MathlibExtTest.Combinatorics.Enumerative.Partition

namespace PondPendCongruencesPondCountInfiniteFamily

open MetaMathlibExt

example : pondCount 53 ≡ 0 [MOD 3] := by
  exact pondCount_infinite_family 1 1 (by decide)

example : pondCount 476 ≡ 0 [MOD 3] := by
  exact pondCount_infinite_family 2 1 (by decide)

example (n : ℕ) : pondCount (27 * n + 26) ≡ 0 [MOD 3] := by
  exact pondCount_infinite_family 1 n (by decide)

example (n : ℕ) : pondCount (243 * n + 233) ≡ 0 [MOD 3] := by
  exact pondCount_infinite_family 2 n (by decide)

end PondPendCongruencesPondCountInfiniteFamily

end MathlibExtTest.Combinatorics.Enumerative.Partition
