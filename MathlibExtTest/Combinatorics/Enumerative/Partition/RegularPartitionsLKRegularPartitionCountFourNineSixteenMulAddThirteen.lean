/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.RegularPartitionsLKRegularPartitionCountFourNineSixteenMulAddThirteen

/-!
# Tests for divisibility by four of regular partition counts

These tests specialize the congruence at positive indices in all three residue classes modulo
three and derive divisibility by four.

Source: Manjil P. Saikia and James A. Sellers, *Generalizing Recent Results of Kathiravan,
Majumdar, Sangale, and Srinivas on `(ℓ, k)`-regular Partitions*, Journal of Integer Sequences
28 (2025), Article 25.6.1, Theorem 14 (`jis-2025-25.6.1-thm-14`).
-/

namespace MathlibExtTest.Combinatorics.Enumerative.Partition.RegularPartitionsLKRegularPartitionCountFourNineSixteenMulAddThirteen

open MetaMathlibExt

example : regularPartitionCount 4 9 29 ≡ 0 [MOD 4] :=
  regularPartitionCount_four_nine_sixteen_mul_add_thirteen 1

example : regularPartitionCount 4 9 45 ≡ 0 [MOD 4] :=
  regularPartitionCount_four_nine_sixteen_mul_add_thirteen 2

example : regularPartitionCount 4 9 61 ≡ 0 [MOD 4] :=
  regularPartitionCount_four_nine_sixteen_mul_add_thirteen 3

example (n : ℕ) : 4 ∣ regularPartitionCount 4 9 (16 * n + 13) :=
  Nat.modEq_zero_iff_dvd.mp (regularPartitionCount_four_nine_sixteen_mul_add_thirteen n)

end MathlibExtTest.Combinatorics.Enumerative.Partition.RegularPartitionsLKRegularPartitionCountFourNineSixteenMulAddThirteen
